// Sano, arXiv:2612.02249v1, Algorithm 6.1 (h=t=0).
// Uses the MIT-licensed YUI Bar–Natan category and differential reduction.
use std::collections::{BTreeMap, BTreeSet};

use num_traits::Zero;
use yui_core::abst::{Field, FieldOps};
use yui_core::num::Sign;
use yui_link::{Edge, Link, Node, Path, Slot};

use crate::ext::{Color, LinkExt};
use crate::kh::{KhAlgGen, KhComplex};
use crate::tng::{
    Cob, CobComp, Dot, End, LcCob, LcCobTrait, Tng, TngComp, TngComplex,
    TngComplexKey as Key, TngComplexVertex,
};

type Operator<R> = BTreeMap<(Key, Key), LcCob<R>>;

fn add<R>(out: &mut Operator<R>, key: (Key, Key), value: LcCob<R>)
where R: Field, for<'a> &'a R: FieldOps<R> {
    if !value.is_zero() {
        let v = out.entry(key).or_insert_with(LcCob::zero);
        *v += value;
        if v.is_zero() {
            out.remove(&key);
        }
    }
}

fn add_product<R>(out: &mut Operator<R>, first: &Operator<R>, second: &Operator<R>)
where R: Field, for<'a> &'a R: FieldOps<R> {
    for (&(a, b), f) in first {
        // Maps stack in application order, so this is second after first.
        for (&(_, c), g) in second.range((b, Key::default())..).take_while(|((s, _), _)| *s == b) {
            add(out, (a, c), f.stack(g).reduce(&R::zero(), &R::zero()));
        }
    }
}

fn lift<R>(op: &Operator<R>, right: &TngComplex<R>) -> Operator<R>
where R: Field, for<'a> &'a R: FieldOps<R> {
    let mut lifted = Operator::new();
    for (&(a, b), f) in op {
        for k in right.keys() {
            let value = f.connect(&Cob::id(right.vertex(k).tng()));
            add(&mut lifted, (a + *k, b + *k), value.reduce(&R::zero(), &R::zero()));
        }
    }
    lifted
}

fn right_chi<R>(left: &TngComplex<R>, right: &TngComplex<R>) -> Operator<R>
where R: Field, for<'a> &'a R: FieldOps<R> {
    let one = *right.keys_of_deg(1).next().unwrap();
    let zero = *right.keys_of_deg(0).next().unwrap();
    let saddle = Cob::from(CobComp::plain(
        right.vertex(&one).tng().clone(), right.vertex(&zero).tng().clone(),
    ));
    let mut op = Operator::new();
    for key in left.keys() {
        let value = saddle.connect(&Cob::id(left.vertex(key).tng()));
        // The odd homotopy is in the right tensor factor.
        let sign = R::from_sign(Sign::from_parity(key.weight() as i64));
        add(&mut op, (*key + one, *key + zero), value.reduce(&R::zero(), &R::zero()) * &sign);
    }
    op
}

fn deloop_op<R>(operator: &mut Operator<R>, key: Key, circle: &TngComp)
where R: Field, for<'a> &'a R: FieldOps<R> {
    let branches = [
        (key + KhAlgGen::X, Some(Dot::X), None),
        (key + KhAlgGen::I, None, Some(Dot::Y)),
    ];
    let changed = operator.extract_if(.., |(a, b), _| *a == key || *b == key).collect::<Vec<_>>();
    for ((a, b), value) in changed {
        let mut sources = Vec::new();
        if a == key {
            for (p, cup, _) in branches {
                sources.push((p, value.clone().cap_off(End::Src, circle, cup)));
            }
        } else {
            sources.push((a, value));
        }
        for (p, f) in sources {
            if b == key {
                for (q, _, cap) in branches {
                    add(operator, (p, q), f.clone().cap_off(End::Tgt, circle, cap)
                        .reduce(&R::zero(), &R::zero()));
                }
            } else {
                add(operator, (p, b), f.reduce(&R::zero(), &R::zero()));
            }
        }
    }
}

fn eliminate_op<R>(
    operator: &mut Operator<R>, source: Key, target: Key,
    inclusion: &[(Key, LcCob<R>)], projection: &[(Key, LcCob<R>)],
) where R: Field, for<'a> &'a R: FieldOps<R> {
    let changed = operator.extract_if(.., |(a, b), _| {
        [source, target].contains(a) || [source, target].contains(b)
    }).collect::<Vec<_>>();
    for ((a, b), value) in changed {
        if a == target || b == source {
            continue;
        }
        let sources = if a == source {
            inclusion.iter().map(|(p, i)| (*p, i.stack(&value))).collect()
        } else {
            vec![(a, value)]
        };
        for (p, f) in sources {
            if b == target {
                for (q, g) in projection {
                    add(operator, (p, *q), f.stack(g).reduce(&R::zero(), &R::zero()));
                }
            } else {
                add(operator, (p, b), f.reduce(&R::zero(), &R::zero()));
            }
        }
    }
}

fn simplify<R>(complex: &mut TngComplex<R>, operators: &mut [&mut Operator<R>])
where R: Field, for<'a> &'a R: FieldOps<R> {
    loop {
        let delooping = complex.iter_verts().find_map(|(k, v)| {
            (0..v.tng().n_comps()).map(|i| v.tng().comp(i))
                .find(|c| c.is_circle()).map(|c| (*k, c.clone()))
        });
        let Some((key, circle)) = delooping else { break };
        for op in operators.iter_mut() {
            deloop_op(op, key, &circle);
        }
        complex.deloop(&key, &circle);
    }

    loop {
        let pivot = complex.iter_verts().flat_map(|(a, v)| v.out_edges().map(move |b| (*a, *b)))
            .filter(|(a, b)| complex.edge(a, b).is_invertible())
            .min_by_key(|(a, b)| (
                complex.vertex(a).out_edges().count() * complex.vertex(b).in_edges().count(), *a, *b
            ));
        let Some((a, b)) = pivot else { break };
        let minus_inverse = -complex.edge(&a, &b).inv().unwrap();
        let inclusion: Vec<_> = complex.vertex(&b).in_edges().filter(|&&k| k != a)
            .map(|&k| (k, complex.edge(&k, &b).stack(&minus_inverse))).collect();
        let projection: Vec<_> = complex.vertex(&a).out_edges().filter(|&&k| k != b)
            .map(|&k| (k, minus_inverse.stack(complex.edge(&a, &k)))).collect();
        for op in operators.iter_mut() {
            eliminate_op(op, a, b, &inclusion, &projection);
        }
        complex.eliminate(&a, &b);
    }
}

fn dot<R>(complex: &TngComplex<R>, edge: Edge) -> Operator<R>
where R: Field, for<'a> &'a R: FieldOps<R> {
    let mut op = Operator::new();
    for (key, vertex) in complex.iter_verts() {
        let mut id = Cob::id(vertex.tng());
        let index = (0..id.n_comps()).find(|&i| {
            let src = id.comp(i).src();
            (0..src.n_comps()).any(|j| src.comp(j).contains(edge))
        }).unwrap();
        *id.comp_mut(index) = id.comp(index).clone().with_dots(1, 0);
        add(&mut op, (*key, *key), LcCob::from(id));
    }
    op
}

fn boundary_score(edges: &BTreeSet<Edge>, node: &Node) -> usize {
    let mut after = edges.clone();
    for e in node.edges() {
        if !after.insert(*e) {
            after.remove(e);
        }
    }
    after.len()
}

/// Sano's quantum degree is the negative of YUI's. Returns dimensions in
/// order (0,-1), (2,-3), (0,1), (-2,3), then sparse entries (x, e1, e2).
pub fn actions<R>(link: &Link, reverse_ties: bool) -> (Vec<usize>, Vec<Vec<(usize, usize, R)>>)
where R: Field, for<'a> &'a R: FieldOps<R> {
    assert!(link.is_knot() && link.n_nodes() != 0 && link.loops().is_empty());
    let colors = link.colored_seifert_circles();
    let mut walk = Vec::new();
    link.traverse_from((0, Slot::SW), |i, p| {
        let edge = link.node(i).edge(p);
        let plus = colors.iter().find(|(path, _)| path.contains(edge)).unwrap().1 == Color::A;
        walk.push((i, p, plus));
    });
    let count = link.n_nodes();
    assert_eq!(walk.len(), 2 * count);
    assert!((0..count).all(|i| walk.iter().filter(|w| w.0 == i).count() == 2));

    let base = link.node(0).edge(Slot::SW);
    let new_edge = link.edges().into_iter().max().unwrap() + 1;
    let (last_node, enter, _) = *walk.last().unwrap();
    let last_slot = link.node(last_node).paired_slot(enter);
    assert_eq!(link.node(last_node).edge(last_slot), base);
    let mut nodes: Vec<Node> = link.nodes().cloned().collect();
    let last = &nodes[last_node];
    let mut edges = *last.edges();
    edges[last_slot.index()] = new_edge;
    nodes[last_node] = Node::new(last.node_type(), None, edges);

    let zero = R::zero();
    let mut complex = TngComplex::init(&zero, &zero, (0, 0), None);
    let mut done = vec![false; count];
    let mut open = BTreeSet::new();
    let mut u = Operator::new();
    // A strand is a maximal run of processed occurrences in the cut traversal.
    let mut xi: BTreeMap<usize, (usize, Operator<R>)> = BTreeMap::new();

    for _ in 0..count {
        let c = (0..count).filter(|&i| !done[i]).min_by_key(|&i| (
            boundary_score(&open, &nodes[i]), if reverse_ties { count - i } else { i }
        )).unwrap();
        for edge in nodes[c].edges() {
            if !open.insert(*edge) {
                open.remove(edge);
            }
        }
        let right = TngComplex::from_node(&zero, &zero, &nodes[c], None);
        let chi = right_chi(&complex, &right);
        u = lift(&u, &right);
        let old = std::mem::take(&mut xi);
        let (mut cursor, mut strand) = (0, None);
        let mut prefix = Operator::new();
        while cursor < walk.len() {
            let (i, _, plus) = walk[cursor];
            if i != c && !done[i] {
                if let Some(start) = strand.take() {
                    xi.insert(start, (cursor, std::mem::take(&mut prefix)));
                }
                cursor += 1;
                continue;
            }
            strand.get_or_insert(cursor);
            let step;
            if i == c {
                let sign = if plus { R::one() } else { -R::one() };
                step = chi.iter().map(|(&key, f)| (key, f * &sign)).collect();
                cursor += 1;
            } else {
                let (end, op) = &old[&cursor];
                step = lift(op, &right);
                cursor = *end;
            }
            // Formula (6.1): compose the later step, then the earlier prefix.
            add_product(&mut u, &step, &prefix);
            for (key, f) in step {
                add(&mut prefix, key, f);
            }
        }
        if let Some(start) = strand.take() {
            xi.insert(start, (cursor, prefix));
        }
        complex.merge(right);
        let mut operators: Vec<_> = xi.values_mut().map(|(_, op)| op).collect();
        operators.push(&mut u);
        simplify(&mut complex, &mut operators);
        done[c] = true;
    }

    assert_eq!(open, BTreeSet::from([base, new_edge]));
    assert_eq!(xi.len(), 1);
    // Glue the two ends of the cut using a crossingless arc; all generators
    // are now circles (prior circles were removed by the earlier deloopings).
    let connector = Tng::from(TngComp::from_path(Path::arc([base, new_edge]), false));
    let mut closer = TngComplex::init(&zero, &zero, (0, 0), None);
    let key = *closer.keys().next().unwrap();
    closer.remove_vertex(&key);
    closer.add_vertex(key, TngComplexVertex::from(connector));
    u = lift(&u, &closer);
    complex.merge(closer);
    let mut x = dot(&complex, base);
    simplify(&mut complex, &mut [&mut x, &mut u]);
    assert!(complex.is_closed());
    assert_eq!(complex.n_edges(), 0, "a field complex must cancel to its homology");

    let shift = KhComplex::<R>::deg_shift_for(link, false);
    let degree = |k: Key| (k.weight() as isize + shift.0, -k.as_gen().rel_q_deg() - shift.1);
    for (operator, shift) in [(&x, (0, 2)), (&u, (-2, 4))] {
        for &(s, t) in operator.keys() {
            let (a, b) = (degree(s), degree(t));
            assert_eq!((b.0 - a.0, b.1 - a.1), shift);
        }
    }
    let parts: Vec<_> = [(0, -1), (2, -3), (0, 1), (-2, 3)].iter().map(|&d| {
        let keys: BTreeSet<_> = complex.keys().copied().filter(|&k| degree(k) == d).collect();
        keys.into_iter().enumerate().map(|(i, k)| (k, i)).collect::<BTreeMap<_, _>>()
    }).collect();
    let matrix = |op: &Operator<R>, source: usize, target: usize| {
        op.iter().filter_map(|((a, b), f)| {
            Some((*parts[target].get(b)?, *parts[source].get(a)?, f.eval(&zero, &zero)))
        }).collect()
    };
    (parts.iter().map(BTreeMap::len).collect(),
        vec![matrix(&x, 0, 2), matrix(&u, 0, 3), matrix(&u, 1, 2)])
}

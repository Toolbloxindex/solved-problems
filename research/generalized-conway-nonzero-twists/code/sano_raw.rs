// Independent small-control route through YUI's original full resolution cube.
use std::io::{self, Read};

use num_traits::Zero;
use yui_core::lc::Lc;
use yui_core::num::FF;
use yui_kh::kh::{KhAlgGen, KhChain, KhComplex};
use yui_link::{Edge, Link, Slot};
use yui_matrix::MatTrait;

type F3 = FF<3>;

fn main() {
    assert_eq!(std::env::args().skip(1).collect::<Vec<_>>(), ["3"]);
    let mut input = String::new();
    io::stdin().read_to_string(&mut input).unwrap();
    let pd: Vec<[Edge; 4]> = input.lines().map(|line| {
        line.split_ascii_whitespace().map(|x| x.parse::<Edge>().unwrap())
            .collect::<Vec<_>>().try_into().unwrap()
    }).collect();
    assert!(pd.len() <= 11, "full cube is a small-control baseline");
    let link = Link::from_pd_code(pd);
    let complex = KhComplex::<F3>::new_no_simplify(&link, &F3::zero(), &F3::zero(), false);
    let kh = complex.homology();
    let e = complex.sl2_map(&link);
    let base = link.node(0).edge(Slot::SW);
    let dot = |z: &KhChain<F3>| z.apply(|generator| {
        let i = e.cube().vertex(generator.state()).circles().iter()
            .position(|c| c.contains(base)).unwrap();
        generator.apply_at(i, |label| if label.is_X() { Lc::zero() } else { Lc::from(KhAlgGen::X) })
    });
    let a = &kh[(0, 1)];
    let b = &kh[(2, 3)];
    let c = &kh[(0, -1)];
    let d = &kh[(-2, -3)];
    println!("dims {} {} {} {}", a.rank(), b.rank(), c.rank(), d.rank());
    let matrices = [
        a.make_matrix(c, dot),
        a.make_matrix(d, |z| e.apply(z)),
        b.make_matrix(c, |z| e.apply(z)),
    ];
    for (i, matrix) in matrices.into_iter().enumerate() {
        let (rows, cols) = matrix.shape();
        let dense = matrix.into_dense();
        for row in 0..rows {
            for col in 0..cols {
                let v = dense[(row, col)];
                if *v.rep() != 0 {
                    println!("{i} {row} {col} {v}");
                }
            }
        }
    }
}

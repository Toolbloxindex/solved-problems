use std::io::{self, Read};

use yui_core::num::FF;
use yui_kh::tng::sano_reducer::cut_actions;
use yui_link::{Edge, Link};

fn run<const P: i32>(link: &Link, reverse_ties: bool) {
    let (degrees, differential, action) = cut_actions::<FF<P>>(link, reverse_ties);
    for (i, (h, q)) in degrees.into_iter().enumerate() {
        println!("v {i} {h} {q}");
    }
    for (tag, entries) in [("d", differential), ("e", action)] {
        for (src, tgt, constant, dot) in entries {
            println!("{tag} {src} {tgt} {constant} {dot}");
        }
    }
}

fn main() {
    let args: Vec<_> = std::env::args().skip(1).collect();
    assert!(args.len() == 1 || (args.len() == 2 && args[1] == "reverse-ties"));
    let mut input = String::new();
    io::stdin().read_to_string(&mut input).unwrap();
    let pd: Vec<[Edge; 4]> = input.lines().map(|line| {
        line.split_ascii_whitespace()
            .map(|x| x.parse::<Edge>().unwrap()).collect::<Vec<_>>().try_into().unwrap()
    }).collect();
    let link = Link::from_pd_code(pd);

    match args[0].as_str() {
        "3" => run::<3>(&link, args.len() == 2),
        "5" => run::<5>(&link, args.len() == 2),
        _ => panic!("supported coefficient fields: 3, 5"),
    }
}

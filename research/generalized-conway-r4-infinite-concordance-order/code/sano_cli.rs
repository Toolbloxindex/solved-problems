use std::io::{self, Read};

use yui_core::num::FF;
use yui_kh::tng::sano_reducer::actions;
use yui_link::{Edge, Link};

fn run<const P: i32>(link: &Link, reverse_ties: bool) {
    let (dims, matrices) = actions::<FF<P>>(link, reverse_ties);
    println!("dims {} {} {} {}", dims[0], dims[1], dims[2], dims[3]);
    for (matrix, entries) in matrices.into_iter().enumerate() {
        for (row, column, value) in entries {
            if *value.rep() != 0 {
                println!("{matrix} {row} {column} {value}");
            }
        }
    }
}

fn main() {
    let args: Vec<_> = std::env::args().skip(1).collect();
    assert!(args.len() == 1 || (args.len() == 2 && args[1] == "reverse-ties"));
    let reverse_ties = args.len() == 2;
    let mut input = String::new();
    io::stdin().read_to_string(&mut input).unwrap();
    let pd: Vec<[Edge; 4]> = input.lines().map(|line| {
        line.split_ascii_whitespace().map(|x| x.parse::<Edge>().unwrap()).collect::<Vec<_>>().try_into().unwrap()
    }).collect();
    let link = Link::from_pd_code(pd);

    match args[0].as_str() {
        "3" => run::<3>(&link, reverse_ties),
        "5" => run::<5>(&link, reverse_ties),
        "7" => run::<7>(&link, reverse_ties),
        _ => panic!("supported coefficient fields: 3, 5, 7"),
    }
}

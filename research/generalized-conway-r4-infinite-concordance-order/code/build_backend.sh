#!/bin/bash
# Build the stage's example in a private copy of the exact P2 YUI snapshot.
set -euo pipefail
cd "$(dirname "$0")/.."
commit=5fa6f2765db65763297a3497c6e5a03d07cf50fd
mkdir -p .scratch/tmp
if [[ ! -d .scratch/yui ]]; then
    archive=../p2-slice-ribbon/.scratch/yui.tar.gz
    if [[ ! -f "$archive" ]]; then
        archive=.scratch/yui.tar.gz
        curl --fail --silent --show-error --location --max-time 60 \
            "https://codeload.github.com/taketo1024/yui/tar.gz/$commit" --output "$archive"
    fi
    printf '%s  %s\n' 44efecb4d7ab0f23743a1246f915afd6ca824c64d795bbf64a882527fe0752f0 "$archive" \
        | sha256sum --check
    mkdir .scratch/yui
    nice -n 10 tar -xzf "$archive" --strip-components=1 -C .scratch/yui
fi
copy_if_changed() {
    cmp -s "$1" "$2" || cp "$1" "$2"
}
copy_if_changed code/sano_reducer.rs .scratch/yui/lib-kh/src/tng/sano_reducer.rs
mkdir -p .scratch/yui/lib-kh/examples
copy_if_changed code/sano_cli.rs .scratch/yui/lib-kh/examples/lts_sano.rs
copy_if_changed code/sano_raw.rs .scratch/yui/lib-kh/examples/lts_raw.rs
module=.scratch/yui/lib-kh/src/tng/mod.rs
if ! rg -qx 'pub mod sano_reducer;' "$module"; then
    printf '\npub mod sano_reducer;\n' >> "$module"
fi
if [[ -x .scratch/cargo/bin/cargo ]]; then
    export PATH="$PWD/.scratch/cargo/bin:$PATH"
    export RUSTUP_HOME="$PWD/.scratch/rustup"
    export CARGO_HOME="$PWD/.scratch/cargo"
fi
export TMPDIR="$PWD/.scratch/tmp"
exec nice -n 10 cargo build --jobs 2 --locked --release --example lts_sano --example lts_raw \
    --manifest-path .scratch/yui/Cargo.toml -p yui-kh

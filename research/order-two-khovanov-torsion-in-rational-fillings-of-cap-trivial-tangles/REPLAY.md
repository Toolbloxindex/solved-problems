# Replay the figure-eight checks

Use Python 3.14.4. The integral implementation emits JSON with crossings,
bigraded groups and Smith invariants. The separate port-graph implementation
emits the determinants, low-degree ranks and independent field-rank checks.
The [input](https://cbz20.raspberryip.com/code/khtpp/examples/ThinLinksAndConwaySpheres/T_4_1.html)
is the T_4_1 data accompanying Kotelskiy, Watson and Zibrowius, *Thin links
and Conway spheres*, Table 1 and §7.6. For the independent parser, save that
page as source-T_4_1.html beside the replay script. Its SHA-256 is
5fbf9e6118ebec426f06d4c8630c20dea28285bbe0133c2db4fdd5c7d6f3cd3c.

~~~sh
sha256sum -c SHA256SUMS
nice -n 10 sh replay.sh
~~~

If the source page changes, identify and validate the Morse word in the paper
against the source before adapting the independent parser. The integral
implementation uses the transcribed word and needs no download.

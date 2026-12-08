Read("code/scan.g");;
Read("code/heisenberg.g");;
SizeScreen([4096, 40]);;

# Record integer value vectors, not only zero masks, for rotations of tensor products.
PickyBaseRows := function(g, named)
    local classes, pos;
    classes := ConjugacyClasses(g);
    pos := List(named, x -> PositionProperty(classes, c -> x in c));
    Assert(0, Length(Set(pos)) = Length(named) and not fail in pos);
    Print("BASE\t", Size(g), "\t", List(Irr(g), chi -> [chi[1], chi{pos}]), "\n");
end;
PickyBaseRows(g0, cols);
PickyBaseRows(h0, cols);
PickyTrace(["COMPLETE", "wreath base"]);
QUIT_GAP(0);

Read("code/check.g");
if LoadPackage("anupq") <> true then Error("ANUPQ unavailable"); fi;

ScanDescendants := function(p, n, seed_limit, per_seed_limit)
    local i, g, seen, cover, pcgs, multiplier, hyperplanes, j, h, pcseries, kernel, k, checked;
    seen := 0;
    for i in [1..NumberSmallGroups(p^n)] do
        g := SmallGroup(p^n, i);
        if NilpotencyClassOfGroup(g) = n-1 then
            cover := PqPCover(g : Prime := p, ClassBound := PClassPGroup(g));
            pcgs := Pcgs(cover);
            multiplier := Subgroup(cover, pcgs{[n+1..Length(pcgs)]});
            if not IsSubgroup(Centre(cover), multiplier) or not IsElementaryAbelian(multiplier)
               or IsomorphismGroups(g, cover/multiplier) = fail then
                Error("last pc generators did not give a central elementary abelian cover kernel");
            fi;
            hyperplanes := MaximalSubgroups(multiplier);
            seen := seen + 1;
            Print("# seed ", p, " ", n, " ", i, " ", Length(hyperplanes), "\n");
            checked := 0;
            for j in [1..Length(hyperplanes)] do
                h := cover/hyperplanes[j];
                pcseries := PCentralSeries(h,p);
                kernel := pcseries[Length(pcseries)-1];
                if Size(h) <> p^(n+1) then Error("expected degree-p extension"); fi;
                if PClassPGroup(h) <> PClassPGroup(g)+1 then
                    Print("# same p-class ", p, " ", n, " ", i, " ", j, "\n");
                    continue;
                fi;
                if Size(kernel) <> p or not IsSubgroup(Centre(h), kernel)
                    or IsomorphismGroups(g, h/kernel) = fail then
                    Error("unexpected parent or central extension size");
                fi;
                k := SocleScan(h,p);
                Print(p, ",", n, ",", i, ",", j, ",", k.e, ",", k.top_count, ",",
                      k.socle_order, ",", k.tested, ",", NilpotencyClassOfGroup(h), ",", k.ms,
                      ",", CodePcGroup(h), "\n");
                checked := checked + 1;
                if checked = per_seed_limit then break; fi;
            od;
            Print("# checked ", p, " ", n, " ", i, " ", checked, "\n");
            if seen = seed_limit then break; fi;
        fi;
    od;
    Print("# complete ", p, " ", n, " ", seen, "\n");
end;

Print("# GAP ", GAPInfo.Version, ", SmallGrp ", PackageInfo("smallgrp")[1].Version,
      ", ANUPQ ", PackageInfo("anupq")[1].Version, "\n");
Print("# p,seed_n,seed_id,hyperplane_id,e,top_multiplicity,socle_order,lines_checked,class,cpu_ms,pc_code\n");
ScanDescendants(3, 7, 2, 20);
ScanDescendants(5, 6, 2, 20);
ScanDescendants(7, 6, 2, 8);

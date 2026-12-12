module

public import PPT2Dim10.Link
public import PPT2Dim10.PackedSemantics

@[expose] public section

namespace QCh

theorem assemble (h : every 100 (multTest 4096 308 2030 xf yc ac) = true) : Checked where
  sqtest := product_ok (by decide) (by decide +kernel) lsRowAll pSqAll
  cutest := product_ok (by decide) (by decide +kernel) lsRowAll pCuAll
  aptest := product_ok (by decide) (by decide +kernel) yfRowAll h
  factors := blockAll
  errors := errAll

end QCh

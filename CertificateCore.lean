module

public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import RankIdentities

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option backward.isDefEq.respectTransparency false

@[expose] public section

section
/-! Generated from the exact v1.68.0 certificate by generate_certificate.py. -/
namespace A181198Reduction.Certificate

def common (m : ℚ) : ℚ := m*(3*m+10)*(3*m+11)*(34*m^3+235*m^2+530*m+389)
def widthDen (m : ℚ) : ℚ := 3*common m
def middleDen (m s : ℚ) : ℚ := 12*common m*(2*m+3)*(2*m+5)*(s-3)*(s-2)*(2*m+s+2)
def rDen (m s : ℚ) : ℚ := middleDen m s*(m+4)
def zDen (m s : ℚ) : ℚ := middleDen m s*(m+3)*(m+4)^2*(s-1)*(s+1)*(s+2)

def x0Num (m : ℚ) : ℚ :=
  ((-14529715200)
    + m*((-94557657600)
    + m*((-281826787968)
    + m*((-510336339904)
    + m*((-627732780064)
    + m*((-555200195760)
    + m*((-364334009216)
    + m*((-180299082176)
    + m*((-67648060224)
    + m*((-19158582800)
    + m*((-4033297952)
    + m*((-612288192)
    + m*((-63385984)
    + m*((-4006912)
    + m*(-116736)))))))))))))))

def x0 (m : ℚ) : ℚ := x0Num m / widthDen m

theorem x0_denominator (m : ℚ) :
  (m*(128370
    + m*(248421
    + m*(188223
    + m*(69945
    + m*(12771
    + m*918)))))) = widthDen m := by
  unfold widthDen common
  ring

def x1Num (m : ℚ) : ℚ :=
  ((-145297152)
    + m*((-526261680)
    + m*((-849751512)
    + m*((-805270276)
    + m*((-495845898)
    + m*((-207243580)
    + m*((-59533640)
    + m*((-11605144)
    + m*((-1469150)
    + m*((-109080)
    + m*(-3608)))))))))))

def x1 (m : ℚ) : ℚ := x1Num m / widthDen m

theorem x1_denominator (m : ℚ) :
  (m*(128370
    + m*(248421
    + m*(188223
    + m*(69945
    + m*(12771
    + m*918)))))) = widthDen m := by
  unfold widthDen common
  ring

def rNum (m s : ℚ) : ℚ :=
  (((-4184557977600) + s*((-7166885806080) + s*(4729214730240 + s*(159227228160 + s*((-294376642560) + s*(1291530240 + s*3228825600))))))
    + m*(((-45747039098880) + s*((-47896953167232) + s*(37131895495584 + s*(576987069456 + s*((-2356774731688) + s*(49825070420 + s*(30593677568 + s*((-1474867048) + s*((-45917560) + s*7787780)))))))))
    + m*(((-214766186144256) + s*((-141696832590720) + s*(134623243223328 + s*((-1252825468672) + s*((-8236663189144) + s*(299839833840 + s*(104722833976 + s*((-7312148248) + s*((-159139008) + s*31373864)))))))))
    + m*(((-593416236734208) + s*((-238935995481120) + s*(298221797171576 + s*((-11226854158132) + s*((-16897619535366) + s*(848134228643 + s*(191821976688 + s*((-16044660486) + s*((-217027042) + s*54478839)))))))))
    + m*(((-1098451753048704) + s*((-238205529546080) + s*(450706023736120 + s*((-30397189560672) + s*((-22939577839938) + s*(1432758142464 + s*(218141225218 + s*((-20598305378) + s*((-135936536) + s*53760354)))))))))
    + m*(((-1459373352480960) + s*((-108869882052832) + s*(491778952011768 + s*((-48043876889532) + s*((-21933018177272) + s*(1604828312880 + s*(165183081836 + s*((-17213755708) + s*((-17773668) + s*33336384)))))))))
    + m*(((-1449868480325184) + s*(56443527464560 + s*(399920010332760 + s*((-51286118655140) + s*((-15297110545844) + s*(1259446805154 + s*(85962251048 + s*((-9843541940) + s*(31307964 + s*13505598)))))))))
    + m*(((-1104868026341760) + s*(146207155390144 + s*(246557073133160 + s*((-39380162665156) + s*((-7931388451966) + s*(713673295057 + s*(30884349532 + s*((-3934271462) + s*(23852218 + s*3582217)))))))))
    + m*(((-655834590862464) + s*(138334600988464 + s*(115936560674744 + s*((-22465496382760) + s*((-3079549479346) + s*(296167012714 + s*(7465738022 + s*((-1099965506) + s*(8392260 + s*600880)))))))))
    + m*(((-305676594482880) + s*(85044297758464 + s*(41376280625400 + s*((-9676061591668) + s*((-892704932892) + s*(90146871784 + s*(1114528152 + s*((-210968256) + s*(1661236 + s*57924)))))))))
    + m*(((-112073212085568) + s*(37721925874832 + s*(10987340221496 + s*((-3161878338116) + s*((-190436614176) + s*(19901561580 + s*(73046216 + s*((-26449072) + s*(178664 + s*2448)))))))))
    + m*(((-32186397120768) + s*(12479675877024 + s*(2067040473360 + s*((-780027626856) + s*((-29011729792) + s*(3100524984 + s*((-4849184) + s*((-1951376) + s*8160))))))))
    + m*(((-7160531047296) + s*(3099922551344 + s*(239802842208 + s*((-142993383280) + s*((-2982775840) + s*(323028048 + s*((-1220576) + s*(-64192))))))))
    + m*(((-1209348296448) + s*(572138808608 + s*(6682276480 + s*((-18886796384) + s*((-184616896) + s*(20181408 + s*(-65088)))))))
    + m*(((-149870118912) + s*(76285643648 + s*((-2985707264) + s*((-1698894592) + s*((-5076736) + s*571136)))))
    + m*(((-12851533824) + s*(6955964672 + s*((-553382912) + s*((-93144832) + s*12288))))
    + m*(((-681302016) + s*(388553472 + s*((-43646976) + s*(-2348032))))
    + m*((-16822272) + s*(10035712 + s*(-1397760))))))))))))))))))))

def r (m s : ℚ) : ℚ := rNum m s / rDen m s

theorem r_denominator (m s : ℚ) :
  (m*((369705600 + s*((-123235200) + s*((-92426400) + s*30808800)))
    + m*((1571937120 + s*((-708831840) + s*((-238940280) + s*100185960)))
    + m*((2883502512 + s*((-1562283264) + s*((-219945828) + s*140105916)))
    + m*((3002675904 + s*((-1841527464) + s*((-50139396) + s*110117076)))
    + m*((1960224192 + s*((-1314110520) + s*(60529332 + s*53234940)))
    + m*((833465088 + s*((-597231336) + s*(57808428 + s*16220484)))
    + m*((231172560 + s*((-174380424) + s*(23309280 + s*3043896)))
    + m*((40388832 + s*((-31726320) + s*(5122272 + s*321840)))
    + m*((4038336 + s*((-3277152) + s*(599616 + s*14688)))
    + m*(176256 + s*((-146880) + s*29376)))))))))))) = rDen m s := by
  unfold rDen middleDen common
  ring

def zNum (m s : ℚ) : ℚ :=
  (((-10243797929164800) + s*(18106941045473280 + s*((-2085424284303360) + s*((-11004895961579520) + s*(4904556565708800 + s*(1218938491330560 + s*((-1035658726502400) + s*(119877622824960 + s*(24029658132480 + s*((-4745820119040) + s*(221958696960 + s*((-46495088640) + s*3874590720))))))))))))
    + m*(((-125897854558371840) + s*(203026953283817472 + s*((-16790825431673856) + s*((-109758512650074624) + s*(44386317556846848 + s*(11712581212078848 + s*((-9013758407770176) + s*(945761576219616 + s*(228207108349296 + s*((-45745378463184) + s*(1748020902192 + s*((-13431091152) + s*((-12334125744) + s*(627509904 + s*(113432400 + s*(-5134800))))))))))))))))
    + m*(((-725770597545197568) + s*(1092206165470930944 + s*((-71244814954489344) + s*((-524938931577051264) + s*(195438404006815680 + s*(52229105416172416 + s*((-37133591474794368) + s*(3579088520838808 + s*(958574082557964 + s*((-191012210082260) + s*(6530421945564 + s*(739975439084 + s*((-130704239004) + s*(3596592068 + s*(506305140 + s*(-21661300))))))))))))))))
    + m*(((-2620744422978631680) + s*(3736649555480411136 + s*((-219257195173130880) + s*((-1597190542313689344) + s*(556623252814309632 + s*(143963049142453120 + s*((-96307585430415880) + s*(8666355677920912 + s*(2408705069475748 + s*((-472116061401956) + s*(15272712525108 + s*(2613941850620 + s*((-375759707060) + s*(9180001268 + s*(996706916 + s*(-39845788))))))))))))))))
    + m*(((-6671957334021273600) + s*(9102414964081987584 + s*((-542286122639524608) + s*((-3460853528414566432) + s*(1147588064489035312 + s*(275318941349366384 + s*((-176351765208214640) + s*(15073915120119410 + s*(4099316668327177 + s*((-785731295285231) + s*(24880741552949 + s*(4633853492113 + s*((-598378222837) + s*(13824511027 + s*(1146139127 + s*(-42257559))))))))))))))))
    + m*(((-12769060101313895424) + s*(16773649044463377408 + s*((-1094899737734141344) + s*((-5669359404029478048) + s*(1814391746401339184 + s*(388308775718337520 + s*((-242257952662750914) + s*(19990038727426142 + s*(5049104184096572 + s*((-943270461500950) + s*(29789205710572 + s*(5246471578450 + s*((-622205279700) + s*(13708792854 + s*(857408222 + s*(-28696320))))))))))))))))
    + m*(((-19116878063717102592) + s*(24272819530370958464 + s*((-1793305737219039072) + s*((-7279736244310448432) + s*(2274009736884091608 + s*(418692442777065132 + s*((-258871326301504532) + s*(20894283936853022 + s*(4682115415653571 + s*((-850972852324313) + s*(27009011181091 + s*(4145184060939 + s*((-453538757239) + s*(9449037633 + s*(438827821 + s*(-13066893))))))))))))))))
    + m*(((-22990212800944289664) + s*(28279624277606111232 + s*((-2378502942727657664) + s*((-7501706393680815136) + s*(2305715488490744896 + s*(352689607924081128 + s*((-220144432769320218) + s*(17537147802707198 + s*(3349338600409658 + s*((-591627563140728) + s*(18862365648834 + s*(2384760296560 + s*((-240086890826) + s*(4650497992 + s*(156951016 + s*(-4047366))))))))))))))))
    + m*(((-22621511741655422592) + s*(26993390600000840512 + s*((-2567261132900471712) + s*((-6303430738953588784) + s*(1916073134907446616 + s*(234853345426287892 + s*((-151163513321588600) + s*(11937190192338458 + s*(1875133882191047 + s*((-321745139248489) + s*(10233595904471 + s*(1019828416715 + s*((-93784146075) + s*(1649444089 + s*(39247165 + s*(-843161))))))))))))))))
    + m*(((-18448901048759612160) + s*(21372462966784267008 + s*((-2272895146318014048) + s*((-4365594861947615232) + s*(1315963493468280352 + s*(124045336509565320 + s*((-84551142138256302) + s*(6618028215446282 + s*(827440067235448 + s*((-137875285013630) + s*(4321516509896 + s*(326346550498 + s*((-27087888480) + s*(419062438 + s*(6724238 + s*(-113180))))))))))))))))
    + m*(((-12583419426483142656) + s*(14159936071111193856 + s*((-1663720241656362592) + s*((-2509517437094904752) + s*(750807332718773688 + s*(51651041415293892 + s*((-38696116574555732) + s*(2989490933117794 + s*(288027159969313 + s*((-46598750891451) + s*(1414336054609 + s*(77761694369 + s*((-5720517325) + s*(74478515 + s*(751319 + s*(-8847))))))))))))))))
    + m*(((-7220968050231976704) + s*(7896497239671698560 + s*((-1013500973949810208) + s*((-1202043208414130176) + s*(356763920355500256 + s*(16598787212744504 + s*((-14502985451585686) + s*(1097073072080282 + s*(78671268388694 + s*((-12356256099096) + s*(354727764654 + s*(13561504016 + s*((-859168358) + s*(8800488 + s*(49208 + s*(-306))))))))))))))))
    + m*(((-3498320371807872768) + s*(3719561145768339328 + s*((-516196867610695392) + s*((-480355853513970928) + s*(141226715639557240 + s*(3893239642624316 + s*((-4439882849147744) + s*(325026183050588 + s*(16653991484864 + s*((-2539271773648) + s*(66808293684 + s*(1673634444 + s*((-86931520) + s*(621468 + s*1428))))))))))))))
    + m*(((-1432594336616236032) + s*(1481884715205499520 + s*((-220353856699362560) + s*((-159924735631131872) + s*(46478161469088816 + s*(552307592151496 + s*((-1103357975592824) + s*(76945405008304 + s*(2673540427656 + s*((-395886841032) + s*(9130942456 + s*(137495840 + s*((-5311032) + s*19856)))))))))))))
    + m*(((-495444652455223296) + s*(498973487275660416 + s*((-78854131172658624) + s*((-44174877514831520) + s*(12658556028604464 + s*((-8033034804144) + s*((-220256487480720) + s*(14329302263616 + s*(313843318464 + s*((-45206815344) + s*(853901744 + s*(6678656 + s*(-147920)))))))))))))
    + m*(((-144255199354571136) + s*(141582785253563264 + s*((-23603155665796896) + s*((-10049794438655328) + s*(2831459295205600 + s*((-28661553140832) + s*((-34752275925984) + s*(2050102313376 + s*(25286757408 + s*((-3561738464) + s*(48812288 + s*142848)))))))))))
    + m*(((-35166300341492352) + s*(33673076477377856 + s*((-5880957215534848) + s*((-1861841080994240) + s*(514189769354112 + s*((-8596276051328) + s*((-4229430458112) + s*(217224067200 + s*(1233028416 + s*((-172820224) + s*1284928))))))))))
    + m*(((-7117050530137344) + s*(6657128638658688 + s*((-1210016216761984) + s*((-276219810574848) + s*(74539987163520 + s*((-1531247280384) + s*((-382359192576) + s*(16041772544 + s*(25544320 + s*(-3887360))))))))))
    + m*(((-1181203415952384) + s*(1080850967880192 + s*((-203149764779520) + s*((-32012839060224) + s*(8414060533504 + s*((-182504465408) + s*((-24135442944) + s*(736523264 + s*(-157696)))))))))
    + m*(((-157975671561216) + s*(141636483928576 + s*((-27352632753152) + s*((-2790483399168) + s*(712046789632 + s*((-14397976576) + s*((-947479040) + s*15819264)))))))
    + m*(((-16598355259392) + s*(14606509469696 + s*((-2879700728832) + s*((-171905178624) + s*(42460402688 + s*((-685709312) + s*(-17374208)))))))
    + m*(((-1318569553920) + s*(1141023741952 + s*((-228147259392) + s*((-6659481600) + s*(1589489664 + s*(-15007744))))))
    + m*(((-74414014464) + s*(63449915392 + s*((-12779683840) + s*((-121016320) + s*28069888))))
    + m*(((-2657402880) + s*(2237456384 + s*((-450748416) + s*65536)))
    + m*((-45121536) + s*(37601280 + s*(-7520256)))))))))))))))))))))))))))

def z (m s : ℚ) : ℚ := zNum m s / zDen m s

theorem z_denominator (m s : ℚ) :
  (m*(((-8872934400) + s*((-1478822400) + s*(12569990400 + s*(1848528000 + s*((-4066761600) + s*((-369705600) + s*369705600))))))
    + m*(((-42902369280) + s*((-2713927680) + s*(59299534080 + s*(3392409600 + s*((-17815057920) + s*((-678481920) + s*1417893120))))))
    + m*(((-91950591168) + s*(1689618912 + s*(124591765008 + s*((-2112023640) + s*((-35054555352) + s*(422404728 + s*2413381512))))))
    + m*(((-115577131104) + s*(9697722960 + s*(154080743016 + s*((-12122153700) + s*((-40905944196) + s*(2424430740 + s*2402332284))))))
    + m*(((-94849848288) + s*(13019679360 + s*(124761289272 + s*((-16274599200) + s*((-31461185712) + s*(3254919840 + s*1549744728))))))
    + m*(((-53451652608) + s*(9688327968 + s*(69524195616 + s*((-12110409960) + s*((-16749950472) + s*(2422081992 + s*677407464))))))
    + m*(((-21137101056) + s*(4606039392 + s*(27234596640 + s*((-5757549240) + s*((-6300800664) + s*(1151509848 + s*203305080))))))
    + m*(((-5872677984) + s*(1460881296 + s*(7506406824 + s*((-1826101620) + s*((-1675118676) + s*(365220324 + s*41389836))))))
    + m*(((-1124708832) + s*(309226560 + s*(1427778168 + s*((-386533200) + s*((-308542368) + s*(77306640 + s*5473032))))))
    + m*(((-141544512) + s*(42085632 + s*(178629264 + s*((-52607040) + s*((-37509408) + s*(10521408 + s*424656))))))
    + m*(((-10544256) + s*(3338496 + s*(13239072 + s*((-4173120) + s*((-2709504) + s*(834624 + s*14688))))))
    + m*((-352512) + s*(117504 + s*(440640 + s*((-146880) + s*((-88128) + s*29376))))))))))))))))) = zDen m s := by
  unfold zDen middleDen common
  ring

theorem denominators_positive {m s : ℚ} (hm : 2≤m) (hs : 4≤s) :
    0<widthDen m ∧ 0<rDen m s ∧ 0<zDen m s := by
  have mp : 0<m := by linarith
  have s1 : 0<s-1 := by linarith
  have s2 : 0<s-2 := by linarith
  have s3 : 0<s-3 := by linarith
  unfold widthDen rDen zDen middleDen common
  exact ⟨by positivity,by positivity,by positivity⟩

end A181198Reduction.Certificate
end

section
namespace A181198Reduction

/-- Consecutive factors starting at x. In the binomial numerator the first
factor may be negative and the product may pass through zero. -/
def riseQ (x : ℚ) : ℕ → ℚ
  | 0 => 1
  | k+1 => (x+k)*riseQ x k

theorem riseQ_cast (a k : ℕ) : riseQ (a:ℚ) k = (a.ascFactorial k : ℚ) := by
  induction k with
  | zero => simp [riseQ]
  | succ k ih => simp [riseQ,Nat.ascFactorial_succ,ih]

theorem riseQ_falling (a k : ℕ) :
    riseQ ((a:ℚ)+1-k) k = (a.descFactorial k : ℚ) := by
  induction k generalizing a with
  | zero => simp [riseQ]
  | succ k ih =>
    rcases a with _|a
    · simp [riseQ]
    · rw [Nat.succ_descFactorial_succ]
      simp only [Nat.cast_succ,Nat.cast_mul,riseQ]
      rw [show (a:ℚ)+1+1-(k+1)=a+1-k by ring,ih]
      ring

def weightQ (m s : ℚ) (j b : ℕ) : ℚ :=
  s/(s-b)*(if b≤2*j then riseQ (2*m+3+s) (2*j-b)
           else (riseQ (2*m+3+s+2*j-b) (b-2*j))⁻¹)*
    riseQ (2*m+4-s) (2*j+b)

theorem weightQ_nat (m s j b : ℕ) (pos : b<s) (h : s≤2*m+3) :
    weightQ m s j b = shiftedWeightRatio m s j b := by
  unfold weightQ shiftedWeightRatio factorialRatio factorialRise
  rw [Nat.cast_sub (show b≤s by omega)]
  split <;> rename_i hb
  · rw [show (2*(m:ℚ)+3+s)=((2*m+2+s+1:ℕ):ℚ) by push_cast; ring,
      show 2*(m:ℚ)+4-s=((2*m+3-s+1:ℕ):ℚ) by rw [Nat.cast_add,Nat.cast_sub h]; push_cast; ring,
      riseQ_cast,riseQ_cast]
  · rw [show 2*(m:ℚ)+3+s+2*j-b=((2*m+2+s+2*j-b+1:ℕ):ℚ) by
          rw [Nat.cast_add,Nat.cast_sub (by omega)]; push_cast; ring,
      show 2*(m:ℚ)+4-s=((2*m+3-s+1:ℕ):ℚ) by rw [Nat.cast_add,Nat.cast_sub h]; push_cast; ring,
      riseQ_cast,riseQ_cast]

def chooseQ (m s : ℚ) (δ e : ℕ) : ℚ :=
  riseQ (2*m+2) δ / riseQ (s+1) e *
    (if e≤δ then (riseQ (2*m+2-s) (δ-e))⁻¹ else riseQ (2*m+2-s+δ-e) (e-δ))

theorem chooseQ_nat (m s δ e : ℕ) (h : s≤2*m+1) :
    chooseQ m s δ e = shiftedChooseRatio (2*m+1) s δ e := by
  unfold chooseQ shiftedChooseRatio factorialRise
  rw [show 2*(m:ℚ)+2=((2*m+1+1:ℕ):ℚ) by push_cast; ring,
      show (s:ℚ)+1=((s+1:ℕ):ℚ) by push_cast; ring, riseQ_cast, riseQ_cast]
  have comp : ((2*m+1-s:ℕ):ℚ)=2*(m:ℚ)+1-s := by rw [Nat.cast_sub h]; push_cast; ring
  split <;> rename_i he
  · congr 2
    rw [← riseQ_cast]
    congr 2
    push_cast
    rw [comp]
    ring
  · rw [← riseQ_falling]
    congr 2
    rw [comp, Nat.cast_sub (show δ≤e by omega)]
    push_cast
    ring

end A181198Reduction
end

section
namespace A181198Reduction.Certificate

/-- Contributions to the same base rank from source ranks s-t and s-t-1. -/
def pairCoeff (m s : ℚ) (j t : ℕ) : ℚ :=
  (s+2*m+2*j+2-t)*weightQ m s j t +
  (s+2*m+2*j+3-t)*weightQ m s j (t+1)/2

def coeff0 (m s : ℚ) : ℚ := pairCoeff m s 0 0

def coeff1 (m s : ℚ) : ℚ :=
  -(m+1)/(2*(2*m+3))*(pairCoeff m s 1 0 + pairCoeff m s 1 1)

def coeff2 (m s : ℚ) : ℚ :=
  (m+1)*(m+2)/(4*(2*m+3)*(2*m+5))*
    (pairCoeff m s 2 0 + 2*pairCoeff m s 2 1 + pairCoeff m s 2 2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
/-- The first interior certificate identity for the three shifted widths. -/
theorem actual_adjoint {m s : ℚ} (hm : 2≤m) (hs : 4≤s) :
    x0 m * coeff0 m s + x1 m * coeff1 m s + coeff2 m s =
      (s+m+1)*(2*m+4-s)*r m s + s*(s+2*m+3)*r m (s+1) := by
  have mp : 0<m := by linarith
  have sp : 0<s := by linarith
  have s1 : 0<s-1 := by linarith
  have s2 : 0<s-2 := by linarith
  have s3 : 0<s-3 := by linarith
  have commonPos : 0<common m := by unfold common; positivity
  unfold x0 x1 r coeff0 coeff1 coeff2 pairCoeff rDen middleDen widthDen
  rw [show s+1-3=s-2 by ring,show s+1-2=s-1 by ring]
  norm_num [weightQ,riseQ]
  rw [show 2*m+3+s-1=2*m+s+2 by ring]
  field_simp
  unfold x0Num x1Num rNum common
  ring

end A181198Reduction.Certificate
end

section
namespace A181198Reduction

/-- Moving a summand forward by b retains exactly those ranks with source
index in [1,U]. The factor p vanishes above V. -/
theorem translateSum (U V b : ℕ) (f p : ℕ→ℚ) (support : ∀ s, V<s → p s=0) :
    ∑ k ∈ Finset.Icc 1 U, f k*p (k+b) =
      ∑ s ∈ Finset.Icc 1 V, (if b<s ∧ s-b≤U then f (s-b) else 0)*p s := by
  classical
  have each (k : ℕ) (hk : k ∈ Finset.Icc 1 U) :
      f k*p (k+b) = ∑ s ∈ Finset.Icc 1 V, if k+b=s then f k*p s else 0 := by
    have hk1 := (Finset.mem_Icc.mp hk).1
    by_cases h : k+b≤V
    · simp [Finset.sum_ite_eq,Finset.mem_Icc,show 1≤k+b by omega,h]
    · simp [Finset.sum_ite_eq,Finset.mem_Icc,h,support (k+b) (by omega)]
  rw [Finset.sum_congr rfl each,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hb : b<s
  · have eq (k : ℕ) : (k+b=s) ↔ s-b=k := by omega
    simp [eq,Finset.sum_ite_eq,Finset.mem_Icc,show 1≤s-b by omega,hb,ite_mul]
  · rw [ite_eq_right (by simp [hb]),zero_mul]
    apply Finset.sum_eq_zero
    intro k hk
    have hk1 := (Finset.mem_Icc.mp hk).1
    exact ite_eq_right (by omega)

def sliceWeight (m j t e k : ℕ) : ℚ :=
  rankWeight (m+j) k * shiftFactor m j * (j.choose t : ℚ) *
    (((k:ℚ)+2*(m+j:ℕ)+2+2*e) / (2:ℚ)^e)

def atBaseRank (m j t e s : ℕ) : ℚ :=
  if t+e<s ∧ s-(t+e)≤2*(m+j) then sliceWeight m j t e (s-(t+e)) else 0

def ordinaryRank (m j s : ℕ) : ℚ :=
  ∑ t ∈ Finset.range (j+1), (atBaseRank m j t 0 s+atBaseRank m j t 1 s)

/-- Each adjacent-sum stencil through the two width shifts of the published
certificate equals its explicit Pascal stencil. -/
private theorem adjacent_small (m j s : ℕ) (hj : j≤2) :
    adjacentSum m j s = ∑ t ∈ Finset.range (j+1),
      (j.choose t:ℚ)*moment m (s+t) 0 := by
  have cases : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases cases with rfl|rfl|rfl <;> norm_num [adjacentSum,Finset.sum_range_succ,Nat.choose]
  ring

private theorem perRank (m j k : ℕ) (hj : j≤2) :
    rankTerm (m+j) k = rankWeight (m+j) k * binRank m j k +
      ∑ t ∈ Finset.range (j+1),
        (sliceWeight m j t 0 k * moment m (k+(t+0)) 0 +
         sliceWeight m j t 1 k * moment m (k+(t+1)) 0) := by
  rw [rank_transport,adjacent_small m j k hj,adjacent_small m j (k+1) hj]
  simp only [mul_add,Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  rw [show k+1+t=k+(t+1) by omega]
  simp [sliceWeight]
  ring

theorem sum_transported (m j : ℕ) (hj : j≤2) :
    ∑ k ∈ Finset.Icc 1 (2*(m+j)), rankTerm (m+j) k =
      (∑ k ∈ Finset.Icc 1 (2*(m+j)), rankWeight (m+j) k * binRank m j k) +
      ∑ s ∈ Finset.Icc 1 (2*m), ordinaryRank m j s * moment m s 0 := by
  simp_rw [perRank m j _ hj]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_add_distrib,
    translateSum _ (2*m) _ _ (fun s => moment m s 0) (fun s hs => moment_outside m s 0 hs)]
  simp only [ordinaryRank,atBaseRank,Finset.sum_mul,add_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_comm

end A181198Reduction
end

section
namespace A181198Reduction

private theorem at_interior (m j s t e : ℕ) (lo : t+e<s) (hi : s≤2*m) :
    atBaseRank m j t e s = rankWeight m s * shiftFactor m j * (j.choose t:ℚ) *
      (((s:ℚ)-t-e+2*(m+j:ℕ)+2+2*e) / (2:ℚ)^e) * weightQ m s j (t+e) := by
  rw [atBaseRank,ite_eq_left ⟨lo,by omega⟩,sliceWeight,rankWeight_shift _ _ _ _ lo (by omega),
    weightQ_nat _ _ _ _ lo (by omega),Nat.cast_sub (by omega)]
  push_cast
  ring

private theorem rank_pair (m j s t : ℕ) (lo : t+1<s) (hi : s≤2*m) :
    atBaseRank m j t 0 s + atBaseRank m j t 1 s =
      rankWeight m s * shiftFactor m j * (j.choose t:ℚ) * Certificate.pairCoeff m s j t := by
  rw [at_interior _ _ _ _ _ (by omega) hi,at_interior _ _ _ _ _ lo hi]
  simp only [Certificate.pairCoeff,Nat.add_zero,Nat.cast_zero,Nat.cast_one,Nat.cast_add,
    sub_zero,pow_zero,pow_one]
  ring

private theorem coeff_at (m j s : ℕ) (lo : j+1<s) (hi : s≤2*m) :
    ordinaryRank m j s =
      ∑ t ∈ Finset.range (j+1), rankWeight m s * shiftFactor m j * (j.choose t:ℚ) *
        Certificate.pairCoeff m s j t := by
  apply Finset.sum_congr rfl
  intro t ht
  have bound := Finset.mem_range.mp ht
  exact rank_pair m j s t (by omega) hi

/-- The checked adjoint is the actual coefficient after moving all three
ordinary moment sums back onto the base ranks. -/
theorem ordinary_adjoint (m s : ℕ) (hm : 2≤m) (hs : 4≤s) (hi : s≤2*m) :
    Certificate.x0 m * ordinaryRank m 0 s + Certificate.x1 m * ordinaryRank m 1 s +
      ordinaryRank m 2 s =
    rankWeight m s * adjoint m (fun k => Certificate.r m k) s := by
  have h := Certificate.actual_adjoint (m:= (m:ℚ)) (s:=(s:ℚ)) (by exact_mod_cast hm) (by exact_mod_cast hs)
  rw [coeff_at _ 0 _ (by omega) hi,coeff_at _ 1 _ (by omega) hi,coeff_at _ 2 _ (by omega) hi]
  unfold Certificate.coeff0 Certificate.coeff1 Certificate.coeff2 at h
  norm_num [Finset.sum_range_succ,shiftFactor,Nat.choose,adjoint]
  apply RectangleEquality.finish (RectangleEquality.scaled (rankWeight m s) h); field_simp; ring

end A181198Reduction
end

section
namespace A181198Reduction.Certificate

def dQ (m s : ℚ) : ℕ → ℕ → ℚ
  | 0, _ => 0
  | j+1, e =>
    (chooseQ m s (2*j+1) (e+1) + 2*chooseQ m s (2*j+1) e -
      (m+j+1)*(dQ m s j e + dQ m s j (e+1))) / (2*(2*(m+j)+3))

theorem dQ_nat (m s j e : ℕ) (hi : s≤2*m+1) :
    dQ m s j e = normalizedPart m s j e := by
  induction j generalizing e with
  | zero => rfl
  | succ j ih =>
    simp only [dQ,normalizedPart,chooseQ_nat m s _ _ hi,ih,Nat.cast_add]

def bQ (m s : ℚ) (j : ℕ) : ℚ :=
  (s+2*(m+j)+2)*dQ m s j 0 +
  ((s+2*(m+j)+4)/2)*(dQ m s j 1 - chooseQ m s (2*j) 1/(m+j+1))

theorem bQ_nat (m s j : ℕ) (hi : s≤2*m+1) : bQ m s j = normalizedRank m j s := by
  simp only [bQ,normalizedRank,dQ_nat m s _ _ hi,chooseQ_nat m s _ _ hi,Nat.cast_add]

def remainder (m s : ℚ) : ℚ :=
  (2*m+4-s)*r m s + x0 m*weightQ m s 0 0*bQ m s 0 +
    x1 m*weightQ m s 1 0*bQ m s 1 + weightQ m s 2 0*bQ m s 2

end A181198Reduction.Certificate
end

section
/-! Dense Horner polynomials for checking the two-variable integer certificate.
Every coefficient computation reduces in the kernel. -/
namespace A181198Reduction.Certificate.Polynomial

structure Model (C : Type) where
  zero : C
  add : C → C → C
  neg : C → C
  mul : C → C → C
  eval : C → ℚ
  eval_zero : eval zero = 0
  eval_add : ∀ a b, eval (add a b) = eval a + eval b
  eval_neg : ∀ a, eval (neg a) = -eval a
  eval_mul : ∀ a b, eval (mul a b) = eval a * eval b

namespace Dense

def eval {C} (f : C → ℚ) (x : ℚ) : List C → ℚ
  | [] => 0
  | a::as => f a + x * eval f x as

def add {C} (plus : C → C → C) : List C → List C → List C
  | [], bs => bs
  | as, [] => as
  | a::as, b::bs => plus a b :: add plus as bs

def mul {C} (z : C) (plus times : C → C → C) : List C → List C → List C
  | [], _ => []
  | a::as, bs => add plus (bs.map (times a)) (z :: mul z plus times as bs)

private theorem eval_add {C} (M : Model C) (x : ℚ) (as bs : List C) :
    eval M.eval x (add M.add as bs) = eval M.eval x as + eval M.eval x bs := by
  induction as generalizing bs with
  | nil => simp [add, eval]
  | cons a as ih =>
    cases bs with
    | nil => simp [add, eval]
    | cons b bs => simp only [add,eval,ih,M.eval_add]; ring

private theorem eval_map_mul {C} (M : Model C) (x : ℚ) (a : C) (bs : List C) :
    eval M.eval x (bs.map (M.mul a)) = M.eval a * eval M.eval x bs := by
  induction bs with
  | nil => simp [eval]
  | cons b bs ih => simp only [List.map_cons,eval,M.eval_mul,ih]; ring

private theorem eval_mul {C} (M : Model C) (x : ℚ) (as bs : List C) :
    eval M.eval x (mul M.zero M.add M.mul as bs) = eval M.eval x as * eval M.eval x bs := by
  induction as with
  | nil => simp [mul,eval]
  | cons a as ih => rw [mul,eval_add,eval_map_mul,eval,M.eval_zero,ih,eval]; ring

private theorem eval_neg {C} (M : Model C) (x : ℚ) (as : List C) :
    eval M.eval x (as.map M.neg) = -eval M.eval x as := by
  induction as with
  | nil => simp [eval]
  | cons a as ih => simp only [List.map_cons,eval,M.eval_neg,ih]; ring

def extend {C} (M : Model C) (x : ℚ) : Model (List C) where
  zero := []
  add := add M.add
  neg := List.map M.neg
  mul := mul M.zero M.add M.mul
  eval := eval M.eval x
  eval_zero := rfl
  eval_add := eval_add M x
  eval_mul := eval_mul M x
  eval_neg := eval_neg M x

end Dense

def integer : Model ℤ where
  zero := 0
  add := (· + ·)
  neg := Neg.neg
  mul := (· * ·)
  eval := Int.cast
  eval_zero := Int.cast_zero
  eval_add := Int.cast_add
  eval_neg := Int.cast_neg
  eval_mul := Int.cast_mul

abbrev Coeffs := List (List ℤ)
def model (m s : ℚ) := Dense.extend (Dense.extend integer s) m

/-- Its operations use only coefficients. The evaluation point enters only in soundness. -/
inductive Expr
  | lit (i : ℤ) | width | rank
  | add (a b : Expr) | neg (a : Expr) | mul (a b : Expr) | pow (a : Expr) (k : ℕ)

instance (n : ℕ) : OfNat Expr n := ⟨.lit n⟩
instance : Neg Expr := ⟨.neg⟩
instance : Add Expr := ⟨.add⟩
instance : Sub Expr := ⟨fun a b => .add a (.neg b)⟩
instance : Mul Expr := ⟨.mul⟩
instance : HPow Expr ℕ Expr := ⟨.pow⟩

def powers (a : Coeffs) : ℕ → Coeffs
  | 0 => [[1]]
  | k+1 => (model 0 0).mul (powers a k) a

def coefficients : Expr → Coeffs
  | .lit i => [[i]]
  | .width => [[],[1]]
  | .rank => [[0,1]]
  | .add a b => (model 0 0).add (coefficients a) (coefficients b)
  | .neg a => (model 0 0).neg (coefficients a)
  | .mul a b => (model 0 0).mul (coefficients a) (coefficients b)
  | .pow a k => powers (coefficients a) k

def value (m s : ℚ) : Expr → ℚ
  | .lit i => (i:ℚ)
  | .width => m
  | .rank => s
  | .add a b => value m s a + value m s b
  | .neg a => -value m s a
  | .mul a b => value m s a * value m s b
  | .pow a k => value m s a ^ k

private theorem power_value (m s : ℚ) (a : Coeffs) (k : ℕ) :
    (model m s).eval (powers a k) = (model m s).eval a ^ k := by
  induction k with
  | zero => simp [powers,model,Dense.extend,integer,Dense.eval]
  | succ k ih => exact ((model m s).eval_mul _ _).trans (by rw [ih,pow_succ])

theorem correct (m s : ℚ) (e : Expr) :
    (model m s).eval (coefficients e) = value m s e := by
  induction e with
  | lit i => simp [coefficients,model,Dense.extend,integer,Dense.eval,value]
  | width => simp [coefficients,model,Dense.extend,integer,Dense.eval,value]
  | rank => simp [coefficients,model,Dense.extend,integer,Dense.eval,value]
  | add a b ha hb => exact ((model m s).eval_add _ _).trans (by rw [ha,hb]; rfl)
  | neg a ha => exact ((model m s).eval_neg _).trans (by rw [ha]; rfl)
  | mul a b ha hb => exact ((model m s).eval_mul _ _).trans (by rw [ha,hb]; rfl)
  | pow a k ha => exact (power_value ..).trans (by rw [ha]; rfl)

private theorem row_zero (s : ℚ) (row : List ℤ) (h : row.all (· == 0) = true) :
    (Dense.extend integer s).eval row = 0 := by
  induction row with
  | nil => rfl
  | cons a row ih =>
    simp only [List.all_cons,Bool.and_eq_true,beq_iff_eq] at h
    rcases h with ⟨rfl, h⟩
    change (0:ℚ) + s * (Dense.extend integer s).eval row = 0
    rw [ih h]; ring

private theorem all_zero (m s : ℚ) (p : Coeffs) (h : p.all (·.all (· == 0)) = true) :
    (model m s).eval p = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    change (Dense.extend integer s).eval a + m*(model m s).eval p = 0
    rw [row_zero _ _ h.1,ih h.2]; ring

theorem zero_of_coefficients (e : Expr) (h : (coefficients e).all (·.all (· == 0)) = true)
    (m s : ℚ) : value m s e = 0 := (correct m s e).symm.trans (all_zero m s _ h)

end A181198Reduction.Certificate.Polynomial

namespace A181198Reduction.Certificate.Polynomial

theorem equal_of_coefficients (a b : Expr)
    (h : (coefficients (.add a (.neg b))).all (·.all (· == 0)) = true)
    (m s : ℚ) : value m s a = value m s b := by
  have h0 := zero_of_coefficients _ h m s
  change value m s a + -value m s b = 0 at h0
  exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using h0)

end A181198Reduction.Certificate.Polynomial
end

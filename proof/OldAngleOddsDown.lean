import OldAngleField
noncomputable section
namespace L29Grid.OldAngleSemantic.LegacyOddsDown
open Unified.Theory07.Grid Unified.Theory07.Grid.Fixed
set_option maxHeartbeats 2500000
set_option maxRecDepth 16384
set_option exponentiation.threshold 12500
def step0 (z : Nat) : Nat := 0
theorem eq0 (z : Nat) : step0 z = Lanes.odds false z 0 := by rfl
def step1 (z : Nat) : Nat := (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (step0 z) z) 0) 224) 180939239376849931507832316020265977675417076661346124034252417779)
theorem eq1 (z : Nat) : step1 z = Lanes.odds false z 1 := by
  unfold step1
  rw [eq0]
  conv_rhs => rw [Lanes.odds]
  rfl
def step2 (z : Nat) : Nat := (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (step1 z) z) 0) 224) 183400997735718638058959286306255990977123431445854234565330681967)
theorem eq2 (z : Nat) : step2 z = Lanes.odds false z 2 := by
  unfold step2
  rw [eq1]
  conv_rhs => rw [Lanes.odds]
  rfl
def step3 (z : Nat) : Nat := (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (step2 z) z) 0) 224) 185930666670004412377013897151859521887152720155452224007611105167)
theorem eq3 (z : Nat) : step3 z = Lanes.odds false z 3 := by
  unfold step3
  rw [eq2]
  conv_rhs => rw [Lanes.odds]
  rfl
def step4 (z : Nat) : Nat := (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (step3 z) z) 0) 224) 188531095574479998564105000608528885829630380577206800567158113630)
theorem eq4 (z : Nat) : step4 z = Lanes.odds false z 4 := by
  unfold step4
  rw [eq3]
  conv_rhs => rw [Lanes.odds]
  rfl
def step5 (z : Nat) : Nat := (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (step4 z) z) 0) 224) 191205295511706665210404362319288160805937194486103350929812838646)
theorem eq5 (z : Nat) : step5 z = Lanes.odds false z 5 := by
  unfold step5
  rw [eq4]
  conv_rhs => rw [Lanes.odds]
  rfl
def step6 (z : Nat) : Nat := (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (step5 z) z) 0) 224) 193956450842810358235014497028918206285159312392378219288515181649)
theorem eq6 (z : Nat) : step6 z = Lanes.odds false z 6 := by
  unfold step6
  rw [eq5]
  conv_rhs => rw [Lanes.odds]
  rfl
def step7 (z : Nat) : Nat := (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (step6 z) z) 0) 224) 196787931877011969304138796255617742143336820602485930519004454373)
theorem eq7 (z : Nat) : step7 z = Lanes.odds false z 7 := by
  unfold step7
  rw [eq6]
  conv_rhs => rw [Lanes.odds]
  rfl
def step8 (z : Nat) : Nat := (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (step7 z) z) 0) 224) 199703308645560294775311222866812079063978847574374610971137853697)
theorem eq8 (z : Nat) : step8 z = Lanes.odds false z 8 := by
  unfold step8
  rw [eq7]
  conv_rhs => rw [Lanes.odds]
  rfl
def step9 (z : Nat) : Nat := (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (step8 z) z) 0) 224) 202706365918425863117797105917440832132610108440154680309049701121)
theorem eq9 (z : Nat) : step9 z = Lanes.odds false z 9 := by
  unfold step9
  rw [eq8]
  conv_rhs => rw [Lanes.odds]
  rfl
def step10 (z : Nat) : Nat := (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (step9 z) z) 0) 224) 205801119596569769424939046465798707432344613912523454054226032436)
theorem eq10 (z : Nat) : step10 z = Lanes.odds false z 10 := by
  unfold step10
  rw [eq9]
  conv_rhs => rw [Lanes.odds]
  rfl
def step11 (z : Nat) : Nat := (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (step10 z) z) 0) 224) 208991834629074727090441977418756826927419724205740871946539614335)
theorem eq11 (z : Nat) : step11 z = Lanes.odds false z 11 := by
  unfold step11
  rw [eq10]
  conv_rhs => rw [Lanes.odds]
  rfl
def step12 (z : Nat) : Nat := (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (step11 z) z) 0) 224) 212283044623233384209976496748186068296355467894020255756721340545)
theorem eq12 (z : Nat) : step12 z = Lanes.odds false z 12 := by
  unfold step12
  rw [eq11]
  conv_rhs => rw [Lanes.odds]
  rfl
def step13 (z : Nat) : Nat := (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (step12 z) z) 0) 224) 215679573337205118357336120696157045389097155380324579848828881993)
theorem eq13 (z : Nat) : step13 z = Lanes.odds false z 13 := by
  unfold step13
  rw [eq12]
  conv_rhs => rw [Lanes.odds]
  rfl
def step14 (z : Nat) : Nat := (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (step13 z) z) 0) 224) 219186558269517396704609878756257159948269466849923353504907400400)
theorem eq14 (z : Nat) : step14 z = Lanes.odds false z 14 := by
  unfold step14
  rw [eq13]
  conv_rhs => rw [Lanes.odds]
  rfl
def step15 (z : Nat) : Nat := (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (step14 z) z) 0) 224) 222809476588021816484851364355534137798654086136698946124823225200)
theorem eq15 (z : Nat) : step15 z = Lanes.odds false z 15 := by
  unfold step15
  rw [eq14]
  conv_rhs => rw [Lanes.odds]
  rfl
def step16 (z : Nat) : Nat := (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (step15 z) z) 0) 224) 226554173673534788190479118378316224148211297668408172110114371842)
theorem eq16 (z : Nat) : step16 z = Lanes.odds false z 16 := by
  unfold step16
  rw [eq15]
  conv_rhs => rw [Lanes.odds]
  rfl
def step17 (z : Nat) : Nat := (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (step16 z) z) 0) 224) 230426894591031109356128334077090860458437131816586089582082138882)
theorem eq17 (z : Nat) : step17 z = Lanes.odds false z 17 := by
  unfold step17
  rw [eq16]
  conv_rhs => rw [Lanes.odds]
  rfl
def step18 (z : Nat) : Nat := (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (step17 z) z) 0) 224) 234434318844788172127539261626257658031627342804700630270466176080)
theorem eq18 (z : Nat) : step18 z = Lanes.odds false z 18 := by
  unfold step18
  rw [eq17]
  conv_rhs => rw [Lanes.odds]
  rfl
def step19 (z : Nat) : Nat := (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (step18 z) z) 0) 224) 238583598824341945085548806079819740474664994889739579478793011055)
theorem eq19 (z : Nat) : step19 z = Lanes.odds false z 19 := by
  unfold step19
  rw [eq18]
  conv_rhs => rw [Lanes.odds]
  rfl
def step20 (z : Nat) : Nat := (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (step19 z) z) 0) 224) 242882402406762520672675811594771447510244544347212364694627119362)
theorem eq20 (z : Nat) : step20 z = Lanes.odds false z 20 := by
  unfold step20
  rw [eq19]
  conv_rhs => rw [Lanes.odds]
  rfl
def step21 (z : Nat) : Nat := (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (step20 z) z) 0) 224) 247338960249088438483183624651556244712267380023308004413794589442)
theorem eq21 (z : Nat) : step21 z = Lanes.odds false z 21 := by
  unfold step21
  rw [eq20]
  conv_rhs => rw [Lanes.odds]
  rfl
def step22 (z : Nat) : Nat := (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (step21 z) z) 0) 224) 251962118384585418641747804551585333398477985257388527860781404198)
theorem eq22 (z : Nat) : step22 z = Lanes.odds false z 22 := by
  unfold step22
  rw [eq21]
  conv_rhs => rw [Lanes.odds]
  rfl
def step23 (z : Nat) : Nat := (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (step22 z) z) 0) 224) 256761396830006093282543000828758387367972804024195928391462954754)
theorem eq23 (z : Nat) : step23 z = Lanes.odds false z 23 := by
  unfold step23
  rw [eq22]
  conv_rhs => rw [Lanes.odds]
  rfl
def step24 (z : Nat) : Nat := (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (step23 z) z) 0) 224) 261747055020879998006475874631258550229486839053791965835957381060)
theorem eq24 (z : Nat) : step24 z = Lanes.odds false z 24 := by
  unfold step24
  rw [eq23]
  conv_rhs => rw [Lanes.odds]
  rfl
def step25 (z : Nat) : Nat := (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (step24 z) z) 0) 224) 266930165021293463313534802841778521521159845767728440406966438111)
theorem eq25 (z : Nat) : step25 z = Lanes.odds false z 25 := by
  unfold step25
  rw [eq24]
  conv_rhs => rw [Lanes.odds]
  rfl
def step26 (z : Nat) : Nat := (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (step25 z) z) 0) 224) 272322693607582220148151667545652835087243883055965378597006164133)
theorem eq26 (z : Nat) : step26 z = Lanes.odds false z 26 := by
  unfold step26
  rw [eq25]
  conv_rhs => rw [Lanes.odds]
  rfl
def step27 (z : Nat) : Nat := (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (step26 z) z) 0) 224) 277937594506707626749144485433192068800382932191139922485604229373)
theorem eq27 (z : Nat) : step27 z = Lanes.odds false z 27 := by
  unfold step27
  rw [eq26]
  conv_rhs => rw [Lanes.odds]
  rfl
def step28 (z : Nat) : Nat := (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (step27 z) z) 0) 224) 283788912285796208364915948284417164985654151816216552432669581570)
theorem eq28 (z : Nat) : step28 z = Lanes.odds false z 28 := by
  unfold step28
  rw [eq27]
  conv_rhs => rw [Lanes.odds]
  rfl
def step29 (z : Nat) : Nat := (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (step28 z) z) 0) 224) 289891899646781073060935646096985276060614456156350241732296884400)
theorem eq29 (z : Nat) : step29 z = Lanes.odds false z 29 := by
  unfold step29
  rw [eq28]
  conv_rhs => rw [Lanes.odds]
  rfl
def step30 (z : Nat) : Nat := (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (step29 z) z) 0) 224) 296263150188468569172165000956259677732276312335610686605534178562)
theorem eq30 (z : Nat) : step30 z = Lanes.odds false z 30 := by
  unfold step30
  rw [eq29]
  conv_rhs => rw [Lanes.odds]
  rfl
def step31 (z : Nat) : Nat := (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (step30 z) z) 0) 224) 302920749069108312299629383000220569366709487893714297540490002800)
theorem eq31 (z : Nat) : step31 z = Lanes.odds false z 31 := by
  unfold step31
  rw [eq30]
  conv_rhs => rw [Lanes.odds]
  rfl
def step32 (z : Nat) : Nat := (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (step31 z) z) 0) 224) 309884444450007353961689828586432536478587866925753706679351841945)
theorem eq32 (z : Nat) : step32 z = Lanes.odds false z 32 := by
  unfold step32
  rw [eq31]
  conv_rhs => rw [Lanes.odds]
  rfl
def step33 (z : Nat) : Nat := (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (step32 z) z) 0) 224) 317175843142948703466670765729642713807495816735771440954160120579)
theorem eq33 (z : Nat) : step33 z = Lanes.odds false z 33 := by
  unfold step33
  rw [eq32]
  conv_rhs => rw [Lanes.odds]
  rfl
def step34 (z : Nat) : Nat := (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (step33 z) z) 0) 224) 324818634543983611983939940807465429802857161717356294953055545171)
theorem eq34 (z : Nat) : step34 z = Lanes.odds false z 34 := by
  unfold step34
  rw [eq33]
  conv_rhs => rw [Lanes.odds]
  rfl
def step35 (z : Nat) : Nat := (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (step34 z) z) 0) 224) 332838847742600491292185371444686798439964745957291018285229756163)
theorem eq35 (z : Nat) : step35 z = Lanes.odds false z 35 := by
  unfold step35
  rw [eq34]
  conv_rhs => rw [Lanes.odds]
  rfl
def step36 (z : Nat) : Nat := (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (step35 z) z) 0) 224) 341265147685451136641354621354678869286546131930893322545615319610)
theorem eq36 (z : Nat) : step36 z = Lanes.odds false z 36 := by
  unfold step36
  rw [eq35]
  conv_rhs => rw [Lanes.odds]
  rfl
def step37 (z : Nat) : Nat := (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (step36 z) z) 0) 224) 350129177495462854476195001130125073683599278214812629624722211028)
theorem eq37 (z : Nat) : step37 z = Lanes.odds false z 37 := by
  unfold step37
  rw [eq36]
  conv_rhs => rw [Lanes.odds]
  rfl
def step38 (z : Nat) : Nat := (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (step37 z) z) 0) 224) 359465955562008530595560201160261742315161925633874299748048136656)
theorem eq38 (z : Nat) : step38 z = Lanes.odds false z 38 := by
  unfold step38
  rw [eq37]
  conv_rhs => rw [Lanes.odds]
  rfl
def step39 (z : Nat) : Nat := (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (step38 z) z) 0) 224) 369314337906173147872150891603008639364892389349870855905528907523)
theorem eq39 (z : Nat) : step39 z = Lanes.odds false z 39 := by
  unfold step39
  rw [eq38]
  conv_rhs => rw [Lanes.odds]
  rfl
def step40 (z : Nat) : Nat := (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (step39 z) z) 0) 224) 379717558692262532319253733619994798220241470740008063114135355622)
theorem eq40 (z : Nat) : step40 z = Lanes.odds false z 40 := by
  unfold step40
  rw [eq39]
  conv_rhs => rw [Lanes.odds]
  rfl
def step41 (z : Nat) : Nat := (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (step40 z) z) 0) 224) 390723864741313620212565436043762763386045571341167717117443626800)
theorem eq41 (z : Nat) : step41 z = Lanes.odds false z 41 := by
  unfold step41
  rw [eq40]
  conv_rhs => rw [Lanes.odds]
  rfl
def step42 (z : Nat) : Nat := (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (step41 z) z) 0) 224) 402387263688815519323388284880890010054285737649859290762740451480)
theorem eq42 (z : Nat) : step42 z = Lanes.odds false z 42 := by
  unfold step42
  rw [eq41]
  conv_rhs => rw [Lanes.odds]
  rfl
def step43 (z : Nat) : Nat := (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (step42 z) z) 0) 224) 414768410263855996841031001338763548825186837269854961247747849987)
theorem eq43 (z : Nat) : step43 z = Lanes.odds false z 43 := by
  unfold step43
  rw [eq42]
  conv_rhs => rw [Lanes.odds]
  rfl
def step44 (z : Nat) : Nat := (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (step43 z) z) 0) 224) 427935661383343488804238334714597312279954673373659880652438257924)
theorem eq44 (z : Nat) : step44 z = Lanes.odds false z 44 := by
  unfold step44
  rw [eq43]
  conv_rhs => rw [Lanes.odds]
  rfl
def step45 (z : Nat) : Nat := (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (step44 z) z) 0) 224) 441966338805748193355196968639666076617002367582632335755796889331)
theorem eq45 (z : Nat) : step45 z = Lanes.odds false z 45 := by
  unfold step45
  rw [eq44]
  conv_rhs => rw [Lanes.odds]
  rfl
def step46 (z : Nat) : Nat := (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (step45 z) z) 0) 224) 456948248595773555841813815034231028366731261398992753917010343207)
theorem eq46 (z : Nat) : step46 z = Lanes.odds false z 46 := by
  unfold step46
  rw [eq45]
  conv_rhs => rw [Lanes.odds]
  rfl
def step47 (z : Nat) : Nat := (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (step46 z) z) 0) 224) 472981520476327013941526580474028608309423586360360920721115969284)
theorem eq47 (z : Nat) : step47 z = Lanes.odds false z 47 := by
  unfold step47
  rw [eq46]
  conv_rhs => rw [Lanes.odds]
  rfl
def step48 (z : Nat) : Nat := (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (step47 z) z) 0) 224) 490180848493647996266673001582175103157038989500737681474611095440)
theorem eq48 (z : Nat) : step48 z = Lanes.odds false z 48 := by
  unfold step48
  rw [eq47]
  conv_rhs => rw [Lanes.odds]
  rfl
def step49 (z : Nat) : Nat := (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (step48 z) z) 0) 224) 508678239002842260276736133717351522144097064576237216624596419796)
theorem eq49 (z : Nat) : step49 z = Lanes.odds false z 49 := by
  unfold step49
  rw [eq48]
  conv_rhs => rw [Lanes.odds]
  rfl
def step50 (z : Nat) : Nat := (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (step49 z) z) 0) 224) 528626405238247839111117942882737856345826361226285734923600200965)
theorem eq50 (z : Nat) : step50 z = Lanes.odds false z 50 := by
  unfold step50
  rw [eq49]
  conv_rhs => rw [Lanes.odds]
  rfl
def step51 (z : Nat) : Nat := (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (step50 z) z) 0) 224) 550202993207155914176877858918767972931370294337562703695992045902)
theorem eq51 (z : Nat) : step51 z = Lanes.odds false z 51 := by
  unfold step51
  rw [eq50]
  conv_rhs => rw [Lanes.odds]
  rfl
def step52 (z : Nat) : Nat := (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (step51 z) z) 0) 224) 573615886535119995631213086957864482417811583458310052789438515940)
theorem eq52 (z : Nat) : step52 z = Lanes.odds false z 52 := by
  unfold step52
  rw [eq51]
  conv_rhs => rw [Lanes.odds]
  rfl
def step53 (z : Nat) : Nat := (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (step52 z) z) 0) 224) 599109925936680884325933668600436237191936542723123832913413561093)
theorem eq53 (z : Nat) : step53 z = Lanes.odds false z 53 := by
  unfold step53
  rw [eq52]
  conv_rhs => rw [Lanes.odds]
  rfl
def step54 (z : Nat) : Nat := (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (step53 z) z) 0) 224) 626975503887224181271325932256270480782259172617222615839618843005)
theorem eq54 (z : Nat) : step54 z = Lanes.odds false z 54 := by
  unfold step54
  rw [eq53]
  conv_rhs => rw [Lanes.odds]
  rfl
def step55 (z : Nat) : Nat := (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (step54 z) z) 0) 224) 657559674808552190113829636268771479844808400549770060514722201200)
theorem eq55 (z : Nat) : step55 z = Lanes.odds false z 55 := by
  unfold step55
  rw [eq54]
  conv_rhs => rw [Lanes.odds]
  rfl
def step56 (z : Nat) : Nat := (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (step55 z) z) 0) 224) 691280683773093328068385002231272581375311395449758268746246416646)
theorem eq56 (z : Nat) : step56 z = Lanes.odds false z 56 := by
  unfold step56
  rw [eq55]
  conv_rhs => rw [Lanes.odds]
  rfl
def step57 (z : Nat) : Nat := (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (step56 z) z) 0) 224) 728647207220287562018027434784314342530733633041637094083881358086)
theorem eq57 (z : Nat) : step57 z = Lanes.odds false z 57 := by
  unfold step57
  rw [eq56]
  conv_rhs => rw [Lanes.odds]
  rfl
def step58 (z : Nat) : Nat := (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (step57 z) z) 0) 224) 770284190490018279847629002486275162103918412072587785174388864263)
theorem eq58 (z : Nat) : step58 z = Lanes.odds false z 58 := by
  unfold step58
  rw [eq57]
  conv_rhs => rw [Lanes.odds]
  rfl
def step59 (z : Nat) : Nat := (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (step58 z) z) 0) 224) 816968080822746660444455002636958505261731649167896135791018492400)
theorem eq59 (z : Nat) : step59 z = Lanes.odds false z 59 := by
  unfold step59
  rw [eq58]
  conv_rhs => rw [Lanes.odds]
  rfl
def step60 (z : Nat) : Nat := (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (step59 z) z) 0) 224) 869675698940343219182806938290955828181843368469050725196890653200)
theorem eq60 (z : Nat) : step60 z = Lanes.odds false z 60 := by
  unfold step60
  rw [eq59]
  conv_rhs => rw [Lanes.odds]
  rfl
def step61 (z : Nat) : Nat := (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (step60 z) z) 0) 224) 929653333350022061885069485759297609435763600777261120038055525835)
theorem eq61 (z : Nat) : step61 z = Lanes.odds false z 61 := by
  unfold step61
  rw [eq60]
  conv_rhs => rw [Lanes.odds]
  rfl
def step62 (z : Nat) : Nat := (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (step61 z) z) 0) 224) 998516543227801473876556114334060395319894237871873054855689268489)
theorem eq62 (z : Nat) : step62 z = Lanes.odds false z 62 := by
  unfold step62
  rw [eq61]
  conv_rhs => rw [Lanes.odds]
  rfl
def step63 (z : Nat) : Nat := (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (step62 z) z) 0) 224) 1078397866686025591786680603480785226945485776901622899244144409968)
theorem eq63 (z : Nat) : step63 z = Lanes.odds false z 63 := by
  unfold step63
  rw [eq62]
  conv_rhs => rw [Lanes.odds]
  rfl
def step64 (z : Nat) : Nat := (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (step63 z) z) 0) 224) 1172171594223940860637696308131288290158136714023503151352330880400)
theorem eq64 (z : Nat) : step64 z = Lanes.odds false z 64 := by
  unfold step64
  rw [eq63]
  conv_rhs => rw [Lanes.odds]
  rfl
def step65 (z : Nat) : Nat := (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (step64 z) z) 0) 224) 1283806984150030466412715004143791936839864020120979641957314773772)
theorem eq65 (z : Nat) : step65 z = Lanes.odds false z 65 := by
  unfold step65
  rw [eq64]
  conv_rhs => rw [Lanes.odds]
  rfl
def step66 (z : Nat) : Nat := (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (step65 z) z) 0) 224) 1418944561428981041824579741422085824928270759081082762163347907853)
theorem eq66 (z : Nat) : step66 z = Lanes.odds false z 66 := by
  unfold step66
  rw [eq65]
  conv_rhs => rw [Lanes.odds]
  rfl
def step67 (z : Nat) : Nat := (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (step66 z) z) 0) 224) 1585879215714743517333353828648213569037479083678857204770800602895)
theorem eq67 (z : Nat) : step67 z = Lanes.odds false z 67 := by
  unfold step67
  rw [eq66]
  conv_rhs => rw [Lanes.odds]
  rfl
def step68 (z : Nat) : Nat := (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (step67 z) z) 0) 224) 1797329777810042652977801005801308711575809628169371498740240683281)
theorem eq68 (z : Nat) : step68 z = Lanes.odds false z 68 := by
  unfold step68
  rw [eq67]
  conv_rhs => rw [Lanes.odds]
  rfl
def step69 (z : Nat) : Nat := (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (step68 z) z) 0) 224) 2073842051319279984205155006693817744125934186349274806238739249939)
theorem eq69 (z : Nat) : step69 z = Lanes.odds false z 69 := by
  unfold step69
  rw [eq68]
  conv_rhs => rw [Lanes.odds]
  rfl
def step70 (z : Nat) : Nat := (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (step69 z) z) 0) 224) 2450904242468239981333365007910875515785194947503688407373055477201)
theorem eq70 (z : Nat) : step70 z = Lanes.odds false z 70 := by
  unfold step70
  rw [eq69]
  conv_rhs => rw [Lanes.odds]
  rfl
def step71 (z : Nat) : Nat := (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (step70 z) z) 0) 224) 2995549629683404421629668343002181185959682713615619164567067805468)
theorem eq71 (z : Nat) : step71 z = Lanes.odds false z 71 := by
  unfold step71
  rw [eq70]
  conv_rhs => rw [Lanes.odds]
  rfl
def step72 (z : Nat) : Nat := (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (step71 z) z) 0) 224) 3851420952450091399238145012431375810519592060362938925871944321316)
theorem eq72 (z : Nat) : step72 z = Lanes.odds false z 72 := by
  unfold step72
  rw [eq71]
  conv_rhs => rw [Lanes.odds]
  rfl
def step73 (z : Nat) : Nat := (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (step72 z) z) 0) 224) 5391989333430127958933403017403926134727428884508114496220722049843)
theorem eq73 (z : Nat) : step73 z = Lanes.odds false z 73 := by
  unfold step73
  rw [eq72]
  conv_rhs => rw [Lanes.odds]
  rfl
def step74 (z : Nat) : Nat := (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (step73 z) z) 0) 224) 8986648889050213264889005029006543557879048140846857493701203416405)
theorem eq74 (z : Nat) : step74 z = Lanes.odds false z 74 := by
  unfold step74
  rw [eq73]
  conv_rhs => rw [Lanes.odds]
  rfl
def step75 (z : Nat) : Nat := (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (step74 z) z) 0) 224) 26959946667150639794667015087019630673637144422540572481103610249216)
theorem eq75 (z : Nat) : step75 z = Lanes.odds false z 75 := by
  unfold step75
  rw [eq74]
  conv_rhs => rw [Lanes.odds]
  rfl
def oddsDown (z : Nat) : Nat :=
  (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (Nat.shiftRight (Nat.add (Nat.mul 0 z) 0) 224) 180939239376849931507832316020265977675417076661346124034252417779) z) 0) 224) 183400997735718638058959286306255990977123431445854234565330681967) z) 0) 224) 185930666670004412377013897151859521887152720155452224007611105167) z) 0) 224) 188531095574479998564105000608528885829630380577206800567158113630) z) 0) 224) 191205295511706665210404362319288160805937194486103350929812838646) z) 0) 224) 193956450842810358235014497028918206285159312392378219288515181649) z) 0) 224) 196787931877011969304138796255617742143336820602485930519004454373) z) 0) 224) 199703308645560294775311222866812079063978847574374610971137853697) z) 0) 224) 202706365918425863117797105917440832132610108440154680309049701121) z) 0) 224) 205801119596569769424939046465798707432344613912523454054226032436) z) 0) 224) 208991834629074727090441977418756826927419724205740871946539614335) z) 0) 224) 212283044623233384209976496748186068296355467894020255756721340545) z) 0) 224) 215679573337205118357336120696157045389097155380324579848828881993) z) 0) 224) 219186558269517396704609878756257159948269466849923353504907400400) z) 0) 224) 222809476588021816484851364355534137798654086136698946124823225200) z) 0) 224) 226554173673534788190479118378316224148211297668408172110114371842) z) 0) 224) 230426894591031109356128334077090860458437131816586089582082138882) z) 0) 224) 234434318844788172127539261626257658031627342804700630270466176080) z) 0) 224) 238583598824341945085548806079819740474664994889739579478793011055) z) 0) 224) 242882402406762520672675811594771447510244544347212364694627119362) z) 0) 224) 247338960249088438483183624651556244712267380023308004413794589442) z) 0) 224) 251962118384585418641747804551585333398477985257388527860781404198) z) 0) 224) 256761396830006093282543000828758387367972804024195928391462954754) z) 0) 224) 261747055020879998006475874631258550229486839053791965835957381060) z) 0) 224) 266930165021293463313534802841778521521159845767728440406966438111) z) 0) 224) 272322693607582220148151667545652835087243883055965378597006164133) z) 0) 224) 277937594506707626749144485433192068800382932191139922485604229373) z) 0) 224) 283788912285796208364915948284417164985654151816216552432669581570) z) 0) 224) 289891899646781073060935646096985276060614456156350241732296884400) z) 0) 224) 296263150188468569172165000956259677732276312335610686605534178562) z) 0) 224) 302920749069108312299629383000220569366709487893714297540490002800) z) 0) 224) 309884444450007353961689828586432536478587866925753706679351841945) z) 0) 224) 317175843142948703466670765729642713807495816735771440954160120579) z) 0) 224) 324818634543983611983939940807465429802857161717356294953055545171) z) 0) 224) 332838847742600491292185371444686798439964745957291018285229756163) z) 0) 224) 341265147685451136641354621354678869286546131930893322545615319610) z) 0) 224) 350129177495462854476195001130125073683599278214812629624722211028) z) 0) 224) 359465955562008530595560201160261742315161925633874299748048136656) z) 0) 224) 369314337906173147872150891603008639364892389349870855905528907523) z) 0) 224) 379717558692262532319253733619994798220241470740008063114135355622) z) 0) 224) 390723864741313620212565436043762763386045571341167717117443626800) z) 0) 224) 402387263688815519323388284880890010054285737649859290762740451480) z) 0) 224) 414768410263855996841031001338763548825186837269854961247747849987) z) 0) 224) 427935661383343488804238334714597312279954673373659880652438257924) z) 0) 224) 441966338805748193355196968639666076617002367582632335755796889331) z) 0) 224) 456948248595773555841813815034231028366731261398992753917010343207) z) 0) 224) 472981520476327013941526580474028608309423586360360920721115969284) z) 0) 224) 490180848493647996266673001582175103157038989500737681474611095440) z) 0) 224) 508678239002842260276736133717351522144097064576237216624596419796) z) 0) 224) 528626405238247839111117942882737856345826361226285734923600200965) z) 0) 224) 550202993207155914176877858918767972931370294337562703695992045902) z) 0) 224) 573615886535119995631213086957864482417811583458310052789438515940) z) 0) 224) 599109925936680884325933668600436237191936542723123832913413561093) z) 0) 224) 626975503887224181271325932256270480782259172617222615839618843005) z) 0) 224) 657559674808552190113829636268771479844808400549770060514722201200) z) 0) 224) 691280683773093328068385002231272581375311395449758268746246416646) z) 0) 224) 728647207220287562018027434784314342530733633041637094083881358086) z) 0) 224) 770284190490018279847629002486275162103918412072587785174388864263) z) 0) 224) 816968080822746660444455002636958505261731649167896135791018492400) z) 0) 224) 869675698940343219182806938290955828181843368469050725196890653200) z) 0) 224) 929653333350022061885069485759297609435763600777261120038055525835) z) 0) 224) 998516543227801473876556114334060395319894237871873054855689268489) z) 0) 224) 1078397866686025591786680603480785226945485776901622899244144409968) z) 0) 224) 1172171594223940860637696308131288290158136714023503151352330880400) z) 0) 224) 1283806984150030466412715004143791936839864020120979641957314773772) z) 0) 224) 1418944561428981041824579741422085824928270759081082762163347907853) z) 0) 224) 1585879215714743517333353828648213569037479083678857204770800602895) z) 0) 224) 1797329777810042652977801005801308711575809628169371498740240683281) z) 0) 224) 2073842051319279984205155006693817744125934186349274806238739249939) z) 0) 224) 2450904242468239981333365007910875515785194947503688407373055477201) z) 0) 224) 2995549629683404421629668343002181185959682713615619164567067805468) z) 0) 224) 3851420952450091399238145012431375810519592060362938925871944321316) z) 0) 224) 5391989333430127958933403017403926134727428884508114496220722049843) z) 0) 224) 8986648889050213264889005029006543557879048140846857493701203416405) z) 0) 224) 26959946667150639794667015087019630673637144422540572481103610249216)
theorem oddsDown_unrolled (z : Nat) : oddsDown z = step75 z := by rfl
theorem oddsDown_exact (z : Nat) : oddsDown z = Lanes.odds false z 75 :=
  (oddsDown_unrolled z).trans (eq75 z)
#print axioms oddsDown_exact
end L29Grid.OldAngleSemantic.LegacyOddsDown

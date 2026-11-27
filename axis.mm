$( An uncompressed Metamath database for the cross-width axis calculation.
   F is any commutative integral domain. Eq is equality and # is inequality.
   Prefix +, -, * denote addition, subtraction and multiplication.
   Interpretation: a=A, b=conjugate(A), and h,k are inverse mirror phases.
   u,v,w,t are negatives of the first Fourier coefficients of the placed pulses.
   The two distinctness and norm hypotheses are proved geometrically in the report.
   This file checks the entire algebraic implication uniform in the ring and widths.
   There are no group, Fourier or complex-analytic axioms in this calculation. $)
$c F |- = # + - * 0 $.
$v a b h k u v w x y z t r $.
va $f F a $.
vb $f F b $.
vh $f F h $.
vk $f F k $.
vu $f F u $.
vv $f F v $.
vw $f F w $.
vx $f F x $.
vy $f F y $.
vz $f F z $.
vt $f F t $.
vr $f F r $.
zero $a F 0 $.
plus $a F + x y $.
minus $a F - x y $.
times $a F * x y $.
ref $a |- = x x $.
${
sym.1 $e |- = x y $.
sym $a |- = y x $.
$}
${
trans.1 $e |- = x y $.
trans.2 $e |- = y z $.
trans $a |- = x z $.
$}
addcomm $a |- = + x y + y x $.
addassoc $a |- = + + x y z + x + y z $.
${
addcong.1 $e |- = x z $.
addcong.2 $e |- = y t $.
addcong $a |- = + x y + z t $.
$}
mulcomm $a |- = * x y * y x $.
mulassoc $a |- = * * x y z * x * y z $.
${
mulcong.1 $e |- = x z $.
mulcong.2 $e |- = y t $.
mulcong $a |- = * x y * z t $.
$}
dist $a |- = * x + y z + * x y * x z $.
subdist $a |- = * - x y z - * x z * y z $.
recover $a |- = + - x y y x $.
${
addcancel.1 $e |- = + x z + y z $.
addcancel $a |- = x y $.
$}
${
mulcancel.1 $e |- # z 0 $.
mulcancel.2 $e |- = * z x * z y $.
mulcancel $a |- = x y $.
$}
${
separate.1 $e |- # x y $.
separate.2 $e |- = * z x * z y $.
separate $a |- = z 0 $.
$}
${
subzero.1 $e |- = - x y 0 $.
subzero $a |- = x y $.
$}
${
crosssum.1 $e |- = + x y + z t $.
crosssum $p |- = - x t - z y $=
vx vt minus vz vy minus vt vy plus vx vt minus vt vy plus plus vz vy
minus vy plus vt plus vz vy minus vt vy plus plus vx vt minus vt vy plus
plus vx vt minus vt plus vy plus vz vy minus vy plus vt plus vx vt minus
vt vy plus plus vt vy vx vt minus plus plus vx vt minus vt plus vy plus
vx vt minus vt vy plus plus vx vt minus vt vy plus plus vt vy vx vt
minus plus plus vx vt minus vt vy plus vx vt minus vt vy plus vx vt minus
ref vt vy plus vt vy plus vt vy plus vt vy vt vy vt ref vy ref
addcong vt vy plus ref trans addcong vx vt minus vt vy plus plus vt vx vt minus
vy plus plus vt vy vx vt minus plus plus vx vt minus vt vy plus plus vt
vx vt minus plus vy plus vt vx vt minus vy plus plus vx vt minus vt vy
plus plus vx vt minus vt plus vy plus vt vx vt minus plus vy plus vx vt
minus vt plus vy plus vx vt minus vt vy plus plus vx vt minus vt vy addassoc
sym vx vt minus vt plus vy vt vx vt minus plus vy vx vt minus vt addcomm
vy ref addcong trans vt vx vt minus vy addassoc trans vt vx vt minus vy plus vt
vy vx vt minus plus vt ref vx vt minus vy addcomm addcong trans trans vx vt minus
vt plus vy plus vt vy vx vt minus plus plus vx vt minus vt plus vy plus
vt vx vt minus plus vy plus vt vy vx vt minus plus plus vx vt minus vt
plus vy vt vx vt minus plus vy vx vt minus vt plus vx vt minus vt plus
vt vx vt minus plus vx vt minus vt vx vt minus vt vx vt minus ref vt
ref addcong vx vt minus vt addcomm trans vy ref addcong vt vx vt minus plus vy plus
vt vy vx vt minus plus plus vt vy vx vt minus plus plus vt vx vt minus
plus vy plus vt vx vt minus vy plus plus vt vy vx vt minus plus plus vt
vx vt minus vy addassoc vt vx vt minus vy plus vt vy vx vt minus plus vt
ref vx vt minus vy addcomm addcong trans vt vy vx vt minus plus plus ref trans trans
sym trans vx vt minus vt plus vy plus vz vt plus vz vy minus vy plus vt
plus vx vt minus vt plus vy plus vx vy plus vz vt plus vx vt minus vt
plus vy vx vy vx vt recover vy ref addcong crosssum.1 trans vz vy minus vy plus vt
plus vz vt plus vz vy minus vy plus vt vz vt vz vy recover vt ref addcong
sym trans trans vz vy minus vy plus vt plus vt vy vz vy minus plus plus vz
vy minus vt vy plus plus vz vy minus vy plus vt plus vy vz vy minus plus
vt plus vt vy vz vy minus plus plus vz vy minus vy plus vt vy vz vy
minus plus vt vz vy minus vy plus vz vy minus vy plus vy vz vy minus plus
vz vy minus vy vz vy minus vy vz vy minus ref vy ref addcong vz vy minus
vy addcomm trans vt ref addcong vy vz vy minus plus vt plus vy vt vz vy minus
plus plus vt vy vz vy minus plus plus vy vz vy minus plus vt plus vy vz
vy minus vt plus plus vy vt vz vy minus plus plus vy vz vy minus vt addassoc
vy vz vy minus vt plus vy vt vz vy minus plus vy ref vz vy minus vt
addcomm addcong trans vy vt vz vy minus plus plus vt vy vz vy minus plus plus vt
vy vz vy minus plus plus vy vt vz vy minus plus plus vt vy plus vz vy
minus plus vt vy vz vy minus plus plus vy vt vz vy minus plus plus vy vt
plus vz vy minus plus vt vy plus vz vy minus plus vy vt plus vz vy minus
plus vy vt vz vy minus plus plus vy vt vz vy minus addassoc sym vy vt plus
vz vy minus vt vy plus vz vy minus vy vt addcomm vz vy minus ref addcong trans
vt vy vz vy minus addassoc trans vt vy vz vy minus plus vt vy vz vy minus
plus vt ref vy vz vy minus plus ref addcong trans trans trans vz vy minus vt vy
plus plus vt vy vz vy minus plus plus vz vy minus vt vy plus plus vz vy
minus vt vy plus plus vt vy vz vy minus plus plus vz vy minus vt vy plus
vz vy minus vt vy plus vz vy minus ref vt vy plus vt vy plus vt vy
plus vt vy vt vy vt ref vy ref addcong vt vy plus ref trans addcong vz vy
minus vt vy plus plus vt vz vy minus vy plus plus vt vy vz vy minus plus
plus vz vy minus vt vy plus plus vt vz vy minus plus vy plus vt vz vy
minus vy plus plus vz vy minus vt vy plus plus vz vy minus vt plus vy plus
vt vz vy minus plus vy plus vz vy minus vt plus vy plus vz vy minus vt
vy plus plus vz vy minus vt vy addassoc sym vz vy minus vt plus vy vt vz
vy minus plus vy vz vy minus vt addcomm vy ref addcong trans vt vz vy minus vy
addassoc trans vt vz vy minus vy plus vt vy vz vy minus plus vt ref vz vy
minus vy addcomm addcong trans trans sym trans trans addcancel
$.
$}
${
mirror.1 $e |- # u v $.
mirror.2 $e |- = * + a u + b * h v * + a v + b * h u $.
mirror $p |- = * a h b $=
va vh times vb vu vv va vh times vb minus mirror.1 va vh times vb minus vu
times va vh times vv times vb vv times minus va vh times vb minus vv times va
vh times vb minus vu times va vh times vu times vb vu times minus va vh times
vv times vb vv times minus va vh times vb vu subdist va vh times vu times vb
vv times va vh times vv times vb vu times va vh times vu times vb vv times
plus va vh times vv times vb vu times plus va vb times vh vu vv times times
plus va vh times vu times vb vv times plus va vb times vh vu vv times times
plus plus va vu plus vb vh vv times plus times va vh times vv times vb vu
times plus va vb times vh vu vv times times plus plus va vh times vu times vb
vv times plus va vb times vh vu vv times times plus plus va vv plus vb vh
vu times plus times va vu plus vb vh vv times plus times va vh times vu times
vb vv times plus va vb times vh vu vv times times plus plus va vb times va
vh vu times times vb vv times vh vu vv times times plus plus plus va vv plus
vb vh vu times plus times va vh times vu times vb vv times plus va vb times
vh vu vv times times plus plus va vh vu times times vb vv times plus va vb
times vh vu vv times times plus plus va vb times va vh vu times times vb vv
times vh vu vv times times plus plus plus va vh times vu times vb vv times plus
va vb times vh vu vv times times plus va vh vu times times vb vv times plus
va vb times vh vu vv times times plus va vh times vu times vb vv times plus
va vh vu times times vb vv times plus va vh vu times times vb vv times plus
va vh times vu times vb vv times va vh vu times times vb vv times va vh
times vu times va vh times vu times va vh vu times times va vh times vu va
vh times vu va vh times va vh times va vh times va vh va vh va ref
vh ref mulcong va vh times ref trans vu ref mulcong va vh times vu times va vh
vu times times va vh vu times times va vh times vu times va vh vu times times
va vh vu times times va vh vu mulassoc va vh vu times va vh vu times va
ref vh vu times ref mulcong trans va vh vu times times ref trans trans vb vv times
vb vv times vb vv times vb vv vb vv vb ref vv ref mulcong vb vv times
ref trans addcong va vh vu times times vb vv times plus ref trans va vb times vh
vu vv times times plus va vb times vh vu vv times times plus va vb times vh
vu vv times times plus va vb times vh vu vv times times va vb times vh vu
vv times times va vb times va vb times va vb times va vb va vb va ref
vb ref mulcong va vb times ref trans vh vu vv times times vh vu vv times times
vh vu vv times times vh vu vv times vh vu vv times vh ref vu vv times
vu vv times vu vv times vu vv vu vv vu ref vv ref mulcong vu vv times
ref trans mulcong vh vu vv times times ref trans addcong va vb times vh vu vv times
times plus ref trans addcong va vh vu times times vb vv times plus va vb times vh
vu vv times times plus plus va vh vu times times va vb times vb vv times vh
vu vv times times plus plus plus va vb times va vh vu times times vb vv times
vh vu vv times times plus plus plus va vh vu times times vb vv times plus va
vb times vh vu vv times times plus plus va vh vu times times vb vv times va
vb times vh vu vv times times plus plus plus va vh vu times times va vb times
vb vv times vh vu vv times times plus plus plus va vh vu times times vb vv
times va vb times vh vu vv times times plus addassoc va vh vu times times vb vv
times va vb times vh vu vv times times plus plus va vh vu times times va vb
times vb vv times vh vu vv times times plus plus va vh vu times times ref vb
vv times va vb times vh vu vv times times plus plus va vb times vb vv times
vh vu vv times times plus plus va vb times vb vv times vh vu vv times times
plus plus vb vv times va vb times vh vu vv times times plus plus va vb times
vb vv times plus vh vu vv times times plus va vb times vb vv times vh vu
vv times times plus plus vb vv times va vb times vh vu vv times times plus plus
vb vv times va vb times plus vh vu vv times times plus va vb times vb vv
times plus vh vu vv times times plus vb vv times va vb times plus vh vu vv
times times plus vb vv times va vb times vh vu vv times times plus plus vb vv
times va vb times vh vu vv times times addassoc sym vb vv times va vb times plus
vh vu vv times times va vb times vb vv times plus vh vu vv times times vb
vv times va vb times addcomm vh vu vv times times ref addcong trans va vb times vb
vv times vh vu vv times times addassoc trans va vb times vb vv times vh vu vv
times times plus va vb times vb vv times vh vu vv times times plus va vb times
ref vb vv times vh vu vv times times plus ref addcong trans addcong trans va vh vu
times times va vb times vb vv times vh vu vv times times plus plus plus va vb
times va vh vu times times vb vv times vh vu vv times times plus plus plus va
vb times va vh vu times times vb vv times vh vu vv times times plus plus plus
va vh vu times times va vb times vb vv times vh vu vv times times plus plus
plus va vb times va vh vu times times plus vb vv times vh vu vv times times
plus plus va vb times va vh vu times times vb vv times vh vu vv times times
plus plus plus va vh vu times times va vb times vb vv times vh vu vv times
times plus plus plus va vh vu times times va vb times plus vb vv times vh vu
vv times times plus plus va vb times va vh vu times times plus vb vv times vh
vu vv times times plus plus va vh vu times times va vb times plus vb vv times
vh vu vv times times plus plus va vh vu times times va vb times vb vv times
vh vu vv times times plus plus plus va vh vu times times va vb times vb vv
times vh vu vv times times plus addassoc sym va vh vu times times va vb times plus
vb vv times vh vu vv times times plus va vb times va vh vu times times plus
vb vv times vh vu vv times times plus va vh vu times times va vb times addcomm
vb vv times vh vu vv times times plus ref addcong trans va vb times va vh vu
times times vb vv times vh vu vv times times plus addassoc trans va vb times va vh
vu times times vb vv times vh vu vv times times plus plus va vb times va vh
vu times times vb vv times vh vu vv times times plus plus va vb times ref va
vh vu times times vb vv times vh vu vv times times plus plus ref addcong trans trans
trans va vv plus vb vh vu times plus times va vb times va vh vu times times
vb vv times vh vu vv times times plus plus plus va vv plus vb vh vu times
plus times va vv plus vb vh vu times plus times va vb times va vh vu times
times vb vv times vh vu vv times times plus plus plus va vv plus vb vh vu
times plus va vv plus vb vh vu times plus va vv plus va vv plus va vv
plus va vv va vv va ref vv ref addcong va vv plus ref trans vb vh vu
times plus vb vh vu times plus vb vh vu times plus vb vh vu times vb vh
vu times vb ref vh vu times vh vu times vh vu times vh vu vh vu vh
ref vu ref mulcong vh vu times ref trans addcong vb vh vu times plus ref trans mulcong
va vv plus vb vh vu times plus times va vb times vb vv times plus va vh
vu times times vh vu vv times times plus plus va vb times va vh vu times times
vb vv times vh vu vv times times plus plus plus va vv plus vb vh vu times
plus times va vv plus vb times va vv plus vh vu times times plus va vb times
vb vv times plus va vh vu times times vh vu vv times times plus plus va vv
plus vb vh vu times dist va vv plus vb times va vv plus vh vu times times
va vb times vb vv times plus va vh vu times times vh vu vv times times plus
va vv plus vb times vb va vv plus times va vb times vb vv times plus va
vv plus vb mulcomm vb va vv plus times va vb times vb vv times plus va vb
times vb vv times plus vb va vv plus times vb va times vb vv times plus va
vb times vb vv times plus vb va vv dist vb va times vb vv times va vb
times vb vv times vb va mulcomm vb vv times ref addcong trans va vb times vb vv
times plus ref trans trans va vv plus vh vu times times vh vu times va vv plus
times va vh vu times times vh vu vv times times plus va vv plus vh vu times
mulcomm vh vu times va vv plus times va vh vu times times vh vu vv times times
plus va vh vu times times vh vu vv times times plus vh vu times va vv plus
times vh vu times va times vh vu times vv times plus va vh vu times times vh
vu vv times times plus vh vu times va vv dist vh vu times va times vh vu
times vv times va vh vu times times vh vu vv times times vh vu times va times
vh va vu times times va vh vu times times vh vu times va times vh vu va
times times vh va vu times times vh vu va mulassoc vh vu va times vh va vu
times vh ref vu va mulcomm mulcong trans vh va vu times times va vh vu times times
va vh vu times times vh va vu times times va vh times vu times va vh vu
times times vh va vu times times vh va times vu times va vh times vu times vh
va times vu times vh va vu times times vh va vu mulassoc sym vh va times vu
va vh times vu vh va mulcomm vu ref mulcong trans va vh vu mulassoc trans va vh
vu times va vh vu times va ref vh vu times ref mulcong trans trans vh vu times
vv times vh vu vv times times vh vu vv times times vh vu times vv times vh
vu vv times times vh vu vv times times vh vu vv mulassoc vh vu vv times vh
vu vv times vh ref vu vv times ref mulcong trans vh vu vv times times ref trans
addcong trans va vh vu times times vh vu vv times times plus ref trans trans addcong trans
va vb times vb vv times plus va vh vu times times vh vu vv times times plus
plus va vb times va vh vu times times vb vv times vh vu vv times times plus
plus plus va vb times va vh vu times times vb vv times vh vu vv times times
plus plus plus va vb times vb vv times plus va vh vu times times vh vu vv
times times plus plus va vb times vb vv times va vh vu times times vh vu vv
times times plus plus plus va vb times va vh vu times times vb vv times vh vu
vv times times plus plus plus va vb times vb vv times va vh vu times times vh
vu vv times times plus addassoc va vb times vb vv times va vh vu times times vh
vu vv times times plus plus va vb times va vh vu times times vb vv times vh
vu vv times times plus plus va vb times ref vb vv times va vh vu times times
vh vu vv times times plus plus va vh vu times times vb vv times vh vu vv
times times plus plus va vh vu times times vb vv times vh vu vv times times plus
plus vb vv times va vh vu times times vh vu vv times times plus plus va vh
vu times times vb vv times plus vh vu vv times times plus va vh vu times times
vb vv times vh vu vv times times plus plus vb vv times va vh vu times times
vh vu vv times times plus plus vb vv times va vh vu times times plus vh vu
vv times times plus va vh vu times times vb vv times plus vh vu vv times times
plus vb vv times va vh vu times times plus vh vu vv times times plus vb vv
times va vh vu times times vh vu vv times times plus plus vb vv times va vh
vu times times vh vu vv times times addassoc sym vb vv times va vh vu times times
plus vh vu vv times times va vh vu times times vb vv times plus vh vu vv
times times vb vv times va vh vu times times addcomm vh vu vv times times ref addcong
trans va vh vu times times vb vv times vh vu vv times times addassoc trans va vh
vu times times vb vv times vh vu vv times times plus va vh vu times times vb
vv times vh vu vv times times plus va vh vu times times ref vb vv times vh
vu vv times times plus ref addcong trans addcong trans va vb times va vh vu times times
vb vv times vh vu vv times times plus plus plus ref trans trans trans sym trans va
vu plus vb vh vv times plus times va vv plus vb vh vu times plus times mirror.2
sym trans va vu plus vb vh vv times plus times va vb times va vh vv times
times vb vu times vh vu vv times times plus plus plus va vh times vv times vb
vu times plus va vb times vh vu vv times times plus plus va vu plus vb vh
vv times plus times va vu plus vb vh vv times plus times va vb times va vh
vv times times vb vu times vh vu vv times times plus plus plus va vu plus vb
vh vv times plus va vu plus vb vh vv times plus va vu plus va vu plus
va vu plus va vu va vu va ref vu ref addcong va vu plus ref trans vb
vh vv times plus vb vh vv times plus vb vh vv times plus vb vh vv times
vb vh vv times vb ref vh vv times vh vv times vh vv times vh vv vh
vv vh ref vv ref mulcong vh vv times ref trans addcong vb vh vv times plus ref
trans mulcong va vu plus vb vh vv times plus times va vb times vb vu times plus
va vh vv times times vh vu vv times times plus plus va vb times va vh vv
times times vb vu times vh vu vv times times plus plus plus va vu plus vb vh
vv times plus times va vu plus vb times va vu plus vh vv times times plus va
vb times vb vu times plus va vh vv times times vh vu vv times times plus plus
va vu plus vb vh vv times dist va vu plus vb times va vu plus vh vv
times times va vb times vb vu times plus va vh vv times times vh vu vv times
times plus va vu plus vb times vb va vu plus times va vb times vb vu times
plus va vu plus vb mulcomm vb va vu plus times va vb times vb vu times plus
va vb times vb vu times plus vb va vu plus times vb va times vb vu times
plus va vb times vb vu times plus vb va vu dist vb va times vb vu times
va vb times vb vu times vb va mulcomm vb vu times ref addcong trans va vb times
vb vu times plus ref trans trans va vu plus vh vv times times vh vv times va
vu plus times va vh vv times times vh vu vv times times plus va vu plus vh
vv times mulcomm vh vv times va vu plus times va vh vv times times vh vu vv
times times plus va vh vv times times vh vu vv times times plus vh vv times va
vu plus times vh vv times va times vh vv times vu times plus va vh vv times
times vh vu vv times times plus vh vv times va vu dist vh vv times va times
vh vv times vu times va vh vv times times vh vu vv times times vh vv times
va times vh va vv times times va vh vv times times vh vv times va times vh
vv va times times vh va vv times times vh vv va mulassoc vh vv va times vh
va vv times vh ref vv va mulcomm mulcong trans vh va vv times times va vh vv
times times va vh vv times times vh va vv times times va vh times vv times va
vh vv times times vh va vv times times vh va times vv times va vh times vv
times vh va times vv times vh va vv times times vh va vv mulassoc sym vh va
times vv va vh times vv vh va mulcomm vv ref mulcong trans va vh vv mulassoc trans
va vh vv times va vh vv times va ref vh vv times ref mulcong trans trans vh
vv times vu times vh vu vv times times vh vu vv times times vh vv times vu
times vh vv vu times times vh vu vv times times vh vv vu mulassoc vh vv vu
times vh vu vv times vh ref vv vu mulcomm mulcong trans vh vu vv times times ref
trans addcong trans va vh vv times times vh vu vv times times plus ref trans trans addcong
trans va vb times vb vu times plus va vh vv times times vh vu vv times times
plus plus va vb times va vh vv times times vb vu times vh vu vv times times
plus plus plus va vb times va vh vv times times vb vu times vh vu vv times
times plus plus plus va vb times vb vu times plus va vh vv times times vh vu
vv times times plus plus va vb times vb vu times va vh vv times times vh vu
vv times times plus plus plus va vb times va vh vv times times vb vu times vh
vu vv times times plus plus plus va vb times vb vu times va vh vv times times
vh vu vv times times plus addassoc va vb times vb vu times va vh vv times times
vh vu vv times times plus plus va vb times va vh vv times times vb vu times
vh vu vv times times plus plus va vb times ref vb vu times va vh vv times
times vh vu vv times times plus plus va vh vv times times vb vu times vh vu
vv times times plus plus va vh vv times times vb vu times vh vu vv times times
plus plus vb vu times va vh vv times times vh vu vv times times plus plus va
vh vv times times vb vu times plus vh vu vv times times plus va vh vv times
times vb vu times vh vu vv times times plus plus vb vu times va vh vv times
times vh vu vv times times plus plus vb vu times va vh vv times times plus vh
vu vv times times plus va vh vv times times vb vu times plus vh vu vv times
times plus vb vu times va vh vv times times plus vh vu vv times times plus vb
vu times va vh vv times times vh vu vv times times plus plus vb vu times va
vh vv times times vh vu vv times times addassoc sym vb vu times va vh vv times
times plus vh vu vv times times va vh vv times times vb vu times plus vh vu
vv times times vb vu times va vh vv times times addcomm vh vu vv times times ref
addcong trans va vh vv times times vb vu times vh vu vv times times addassoc trans va
vh vv times times vb vu times vh vu vv times times plus va vh vv times times
vb vu times vh vu vv times times plus va vh vv times times ref vb vu times
vh vu vv times times plus ref addcong trans addcong trans va vb times va vh vv times
times vb vu times vh vu vv times times plus plus plus ref trans trans trans va vh
times vv times vb vu times plus va vb times vh vu vv times times plus plus va
vb times va vh vv times times vb vu times vh vu vv times times plus plus plus
va vh times vv times vb vu times plus va vb times vh vu vv times times plus
plus va vh vv times times vb vu times plus va vb times vh vu vv times times
plus plus va vb times va vh vv times times vb vu times vh vu vv times times
plus plus plus va vh times vv times vb vu times plus va vb times vh vu vv
times times plus va vh vv times times vb vu times plus va vb times vh vu vv
times times plus va vh times vv times vb vu times plus va vh vv times times vb
vu times plus va vh vv times times vb vu times plus va vh times vv times vb
vu times va vh vv times times vb vu times va vh times vv times va vh times
vv times va vh vv times times va vh times vv va vh times vv va vh times
va vh times va vh times va vh va vh va ref vh ref mulcong va vh times
ref trans vv ref mulcong va vh times vv times va vh vv times times va vh vv
times times va vh times vv times va vh vv times times va vh vv times times va
vh vv mulassoc va vh vv times va vh vv times va ref vh vv times ref mulcong
trans va vh vv times times ref trans trans vb vu times vb vu times vb vu times
vb vu vb vu vb ref vu ref mulcong vb vu times ref trans addcong va vh vv
times times vb vu times plus ref trans va vb times vh vu vv times times plus va
vb times vh vu vv times times plus va vb times vh vu vv times times plus va
vb times vh vu vv times times va vb times vh vu vv times times va vb times
va vb times va vb times va vb va vb va ref vb ref mulcong va vb times
ref trans vh vu vv times times vh vu vv times times vh vu vv times times vh
vu vv times vh vu vv times vh ref vu vv times vu vv times vu vv times
vu vv vu vv vu ref vv ref mulcong vu vv times ref trans mulcong vh vu vv
times times ref trans addcong va vb times vh vu vv times times plus ref trans addcong va
vh vv times times vb vu times plus va vb times vh vu vv times times plus plus
va vh vv times times va vb times vb vu times vh vu vv times times plus plus
plus va vb times va vh vv times times vb vu times vh vu vv times times plus
plus plus va vh vv times times vb vu times plus va vb times vh vu vv times
times plus plus va vh vv times times vb vu times va vb times vh vu vv times
times plus plus plus va vh vv times times va vb times vb vu times vh vu vv
times times plus plus plus va vh vv times times vb vu times va vb times vh vu
vv times times plus addassoc va vh vv times times vb vu times va vb times vh vu
vv times times plus plus va vh vv times times va vb times vb vu times vh vu
vv times times plus plus va vh vv times times ref vb vu times va vb times vh
vu vv times times plus plus va vb times vb vu times vh vu vv times times plus
plus va vb times vb vu times vh vu vv times times plus plus vb vu times va
vb times vh vu vv times times plus plus va vb times vb vu times plus vh vu
vv times times plus va vb times vb vu times vh vu vv times times plus plus vb
vu times va vb times vh vu vv times times plus plus vb vu times va vb times
plus vh vu vv times times plus va vb times vb vu times plus vh vu vv times
times plus vb vu times va vb times plus vh vu vv times times plus vb vu times
va vb times vh vu vv times times plus plus vb vu times va vb times vh vu
vv times times addassoc sym vb vu times va vb times plus vh vu vv times times va
vb times vb vu times plus vh vu vv times times vb vu times va vb times addcomm
vh vu vv times times ref addcong trans va vb times vb vu times vh vu vv times
times addassoc trans va vb times vb vu times vh vu vv times times plus va vb times
vb vu times vh vu vv times times plus va vb times ref vb vu times vh vu
vv times times plus ref addcong trans addcong trans va vh vv times times va vb times vb
vu times vh vu vv times times plus plus plus va vb times va vh vv times times
vb vu times vh vu vv times times plus plus plus va vb times va vh vv times
times vb vu times vh vu vv times times plus plus plus va vh vv times times va
vb times vb vu times vh vu vv times times plus plus plus va vb times va vh
vv times times plus vb vu times vh vu vv times times plus plus va vb times va
vh vv times times vb vu times vh vu vv times times plus plus plus va vh vv
times times va vb times vb vu times vh vu vv times times plus plus plus va vh
vv times times va vb times plus vb vu times vh vu vv times times plus plus va
vb times va vh vv times times plus vb vu times vh vu vv times times plus plus
va vh vv times times va vb times plus vb vu times vh vu vv times times plus
plus va vh vv times times va vb times vb vu times vh vu vv times times plus
plus plus va vh vv times times va vb times vb vu times vh vu vv times times
plus addassoc sym va vh vv times times va vb times plus vb vu times vh vu vv
times times plus va vb times va vh vv times times plus vb vu times vh vu vv
times times plus va vh vv times times va vb times addcomm vb vu times vh vu vv
times times plus ref addcong trans va vb times va vh vv times times vb vu times vh
vu vv times times plus addassoc trans va vb times va vh vv times times vb vu times
vh vu vv times times plus plus va vb times va vh vv times times vb vu times
vh vu vv times times plus plus va vb times ref va vh vv times times vb vu
times vh vu vv times times plus plus ref addcong trans trans trans sym trans trans addcancel crosssum
trans va vh times vb minus vv times va vh times vv times vb vv times minus va
vh times vb vv subdist sym trans separate subzero
$.
$}
${
cross-width-axis.1 $e |- # a 0 $.
cross-width-axis.2 $e |- # u v $.
cross-width-axis.3 $e |- = * + a u + b * h v * + a v + b * h u $.
cross-width-axis.4 $e |- # w t $.
cross-width-axis.5 $e |- = * + a w + b * k t * + a t + b * k w $.
cross-width-axis $p |- = h k $=
vh vk va cross-width-axis.1 va vh times vb va vk times va vb vh vu vv cross-width-axis.2 cross-width-axis.3
mirror va vk times vb va vb vk vw vt cross-width-axis.4 cross-width-axis.5 mirror sym trans mulcancel
$.
$}

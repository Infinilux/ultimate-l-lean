import UltimateL_WoodinGHMartinBinaryAmalgam
import UltimateL_WoodinGHResponseEquations

/-! Martin--Steel Claim 1 feedback: given the original I strategy S, a new
II strategy actually generates y by routing x and S(y) into two disjoint
digit lanes. S(y) is one turn delayed; a native simultaneous play supplies
the solution, and the prefix argument proves it unique and nonexpansive
in x. None of the runs or new strategies are supplied as assumptions. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Category
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R I E O L P f : M.Domain} (real : Baire_d J w R)
    (fs : Fseq_space_d J w w I) (clock : GhExactClock Z w E O)

include real in
theorem gh_martin_delayed_fixed {d : M.Domain} (delay : GhOneDelay Z w R d) :
    ∃ y, M.mem y R ∧ Rd_entry_d y y d := by
  have hw := real.1
  obtain ⟨Y,sp⟩ := ZF.exists_functionSpace Z J R R
  obtain ⟨F,ff,fr⟩ := ZF.exists_constantFunction Z J (source:=w) ((sp d).mpr delay.1)
  have val {i g} (ig : Rd_entry_d i g F) : g=d := ((fr i g).mp ig).2
  obtain ⟨C,cf,solution⟩ := gh_solve_response_equations Z real ff
    (fun _ g ig => (val ig).symm ▸ delay.1) (by
      intro _ g p q x x' y y' ig pw qp xy xy' near
      obtain rfl := val ig
      obtain ⟨q',qp',qw⟩ := hw.1.2 p pw
      have qw' := (qp'.eq Z.1 qp) ▸ qw
      exact delay.2 p pw q qw' qp x (delay.1.input_mem_of_pairMember xy) x' (delay.1.input_mem_of_pairMember xy')
        y (delay.1.output_mem_of_pairMember xy) y' (delay.1.output_mem_of_pairMember xy') xy xy' near)
  have next {i j x a} (ji : M.SuccessorOf j i) (iw : M.mem i w) (jx : Rd_entry_d j x C) (ia : Rd_entry_d i a C) :
      Rd_entry_d x a d := by
    obtain ⟨a',_,xa⟩ := delay.1.2.2 x (cf.output_mem_of_pairMember jx)
    have ia' := solution i j d x a' ji ((fr i d).mpr ⟨iw,rfl⟩) jx xa
    exact cf.1.2 _ _ _ ia' ia ▸ xa
  have tight : ∀ p, M.mem p w → ∀ i j x y, Rd_entry_d i x C → Rd_entry_d j y C → Initial (M:=M) p x y := by
    apply hw.induction (fun p => ∀ i j x y, Rd_entry_d i x C → Rd_entry_d j y C → Initial (M:=M) p x y)
    · obtainₛ T,tr := ⟪p ∈ w | ∀ i j x y, rd_entry0_sat_l(i,x,C) → rd_entry0_sat_l(j,y,C) → Initial(p,x,y)⟫
      exact ⟨T,tr⟩
    · exact fun z zero _ _ _ _ _ _ i iz => (zero i iz).elim
    · intro p pw ih q qp i j x y ix jy
      have iw := cf.input_mem_of_pairMember ix
      have jw := cf.input_mem_of_pairMember jy
      obtain ⟨s,si,sw⟩ := hw.1.2 i iw
      obtain ⟨t,tj,tw⟩ := hw.1.2 j jw
      obtain ⟨a,ar,sa⟩ := cf.2.2 s sw
      obtain ⟨b,br,tb⟩ := cf.2.2 t tw
      obtain ⟨q',qp',qw⟩ := hw.1.2 p pw
      have qw' := (qp'.eq Z.1 qp) ▸ qw
      exact delay.2 p pw q qw' qp a ar b br x (cf.output_mem_of_pairMember ix) y (cf.output_mem_of_pairMember jy)
        (next si iw sa ix) (next tj jw tb jy) (ih s t a b sa tb)
  obtain ⟨z,_,zw⟩ := hw.1.1
  obtain ⟨t,tz,tw⟩ := hw.1.2 z zw
  obtain ⟨x,xr,zx⟩ := cf.2.2 z zw
  obtain ⟨y,yr,ty⟩ := cf.2.2 t tw
  have eq : y=x := by
    apply Fn0_d.ext_l Z.1 (fn0_of_function_l K ((real.2 y).mp yr)) (fn0_of_function_l K ((real.2 x).mp xr))
    intro p pw
    obtain ⟨q,qp,qw⟩ := hw.1.2 p pw
    obtain ⟨b,_,pb⟩ := ((real.2 y).mp yr).2.2 p pw
    exact ⟨b,pb,tight q qw t z y x ty zx p qp.predecessor_mem b pb⟩
  have edge := next tz zw ty zx
  exact ⟨x,xr,eq ▸ edge⟩

set_predicate GhMSLaneRead / ghMSLaneRead_m (L P x v i d) in M :=
  ⟪(∃ k, rd_entry0_sat_l(k,i,L) ∧ rd_entry0_sat_l(k,d,x)) ∨
    ∃ k, rd_entry0_sat_l(k,i,P) ∧ rd_entry0_sat_l(k,d,v)⟫

set_predicate GhMSEcho / ghMSEcho_m (w R L P f x a y) in M :=
  ⟪∃ v ∈ R, rd_entry0_sat_l(a,v,f) ∧ ∀ i ∈ w, ∀ d,
    rd_entry0_sat_l(i,d,y) ↔ GhMSLaneRead(L,P,x,v,i,d)⟫

variable (left : M.IsSetInjectionFromTo J L w w) (right : M.IsSetInjectionFromTo J P w w)
    (disj : ∀ k l i, Rd_entry_d k i L → ¬ Rd_entry_d l i P)
    (cover : ∀ i, M.mem i w → ∃ k, Rd_entry_d k i L ∨ Rd_entry_d k i P)
    (lo : ∀ k i, Rd_entry_d k i L → M.MemberSubset k i)
    (hi : ∀ k i, Rd_entry_d k i P → M.MemberSubset k i)
    (slow : GhOneDelay Z w R f)

include real left right disj cover slow in
private theorem ms_echo_exists {x a : M.Domain} (xr : M.mem x R) (ar : M.mem a R) :
    ∃ y, M.mem y R ∧ GhMSEcho (M:=M) w R L P f x a y := by
  obtain ⟨v,vr,av⟩ := slow.1.2.2 a ar
  obtainₛ (point) y,yf,yr := ⟪i ∈ w ↦ d ∈ w | GhMSLaneRead(L,P,x,v,i,d)⟫ using J
  case value =>
    intro i iw
    obtain ⟨k,ki|ki⟩ := cover i iw
    · obtain ⟨d,dw,kd⟩ := ((real.2 x).mp xr).2.2 k (left.1.input_mem_of_pairMember ki)
      refine ⟨d,dw,.inl ⟨k,ki,kd⟩,?_⟩
      rintro b (⟨k',ki',kb⟩|⟨k',ki',_⟩)
      · obtain rfl := left.2 _ _ _ ki ki'
        exact ((real.2 x).mp xr).1.2 _ _ _ kd kb
      · exact (disj _ _ _ ki ki').elim
    · obtain ⟨d,dw,kd⟩ := ((real.2 v).mp vr).2.2 k (right.1.input_mem_of_pairMember ki)
      refine ⟨d,dw,.inr ⟨k,ki,kd⟩,?_⟩
      rintro b (⟨k',ki',_⟩|⟨k',ki',kb⟩)
      · exact (disj _ _ _ ki' ki).elim
      · obtain rfl := right.2 _ _ _ ki ki'
        exact ((real.2 v).mp vr).1.2 _ _ _ kd kb
  exact ⟨y,(real.2 y).mpr yf,v,vr,av,fun i iw d => (yr i d).trans (and_iff_right iw)⟩

include real slow in
private theorem ms_echo_unique {x a b b' : M.Domain} (br : M.mem b R) (br' : M.mem b' R)
    (u : GhMSEcho (M:=M) w R L P f x a b) (v : GhMSEcho (M:=M) w R L P f x a b') : b=b' := by
  obtain ⟨v₀,_,av,raw⟩ := u
  obtain ⟨t,_,at',raw'⟩ := v
  obtain rfl := slow.1.1.2 _ _ _ av at'
  apply Fn0_d.ext_l Z.1 (fn0_of_function_l K ((real.2 b).mp br)) (fn0_of_function_l K ((real.2 b').mp br'))
  intro i iw
  obtain ⟨d,_,id'⟩ := ((real.2 b).mp br).2.2 i iw
  exact ⟨d,id',(raw' i iw d).mpr ((raw i iw d).mp id')⟩

include real left right lo hi slow in
private theorem ms_echo_step {x x' a a' b b' p q : M.Domain}
    (pw : M.mem p w) (sq : M.SuccessorOf q p) (u : GhMSEcho (M:=M) w R L P f x a b)
    (v : GhMSEcho (M:=M) w R L P f x' a' b')
    (near : Initial (M:=M) q x x') (before : Initial (M:=M) p a a') : Initial (M:=M) q b b' := by
  obtain ⟨r,rr,ar,ur⟩ := u
  obtain ⟨s,sr,as',vr⟩ := v
  obtain ⟨q',sq',qw⟩ := real.1.1.2 p pw
  have qw' := (sq'.eq Z.1 sq) ▸ qw
  have prior := slow.2 p pw q qw' sq a (slow.1.input_mem_of_pairMember ar) a' (slow.1.input_mem_of_pairMember as')
    r rr s sr ar as' before
  intro i iq d id'
  have iw := real.1.transitive K q qw' i iq
  have within {k} (kw : M.mem k w) (le : M.MemberSubset k i) : M.mem k q := by
    rcases (real.1.isOrdinal K).compare_eq_l Z.1 kw iw with eq|lt|gt
    · exact eq.symm ▸ iq
    · exact ((real.1.isOrdinal K).mem qw').transitive i iq k lt
    · exact (KP.mem_irrefl_d K i (le i gt)).elim
  apply (vr i iw d).mpr
  rcases (ur i iw d).mp id' with ⟨k,ki,kd⟩|⟨k,ki,kd⟩
  · exact .inl ⟨k,ki,near k (within (left.1.input_mem_of_pairMember ki) (lo _ _ ki)) d kd⟩
  · exact .inr ⟨k,ki,prior k (within (right.1.input_mem_of_pairMember ki) (hi _ _ ki)) d kd⟩

include real left right disj cover lo hi slow in
private theorem ms_echo_fixed {x : M.Domain} (xr : M.mem x R) :
    ∃ y, M.mem y R ∧ GhMSEcho (M:=M) w R L P f x y y := by
  obtainₛ (point) d,df,dr := ⟪a ∈ R ↦ b ∈ R | b ∈ R ∧ GhMSEcho(w,R,L,P,f,x,a,b)⟫ using J
  case total => exact fun a ar => ms_echo_exists Z real left right disj cover slow xr ar
  case unique => exact fun _ _ b b' h h' => ms_echo_unique Z real slow h.1 h'.1 h.2 h'.2
  have sd : GhOneDelay Z w R d := by
    refine ⟨df,?_⟩
    intro p pw q _ qp a _ a' _ b _ b' _ ab ab' near
    exact ms_echo_step Z real left right lo hi slow pw qp ((dr a b).mp ab).2.2 ((dr a' b').mp ab').2.2
      (fun _ _ _ e => e) near
  obtain ⟨y,yr,yy⟩ := gh_martin_delayed_fixed Z real sd
  exact ⟨y,yr,((dr y y).mp yy).2.2⟩

include real left right lo hi slow in
private theorem ms_echo_fixed_cont :
    ∀ p, M.mem p w → ∀ x x' a b, GhMSEcho (M:=M) w R L P f x a a → GhMSEcho (M:=M) w R L P f x' b b →
      Initial (M:=M) p x x' → Initial (M:=M) p a b := by
  apply real.1.induction (fun p => ∀ x x' a b, GhMSEcho (M:=M) w R L P f x a a → GhMSEcho (M:=M) w R L P f x' b b →
      Initial (M:=M) p x x' → Initial (M:=M) p a b)
  · obtainₛ T,tr := ⟪p ∈ w | ∀ x x' a b, GhMSEcho(w,R,L,P,f,x,a,a) → GhMSEcho(w,R,L,P,f,x',b,b) →
      Initial(p,x,x') → Initial(p,a,b)⟫
    exact ⟨T,tr⟩
  · exact fun z zero _ _ _ _ _ _ _ i iz => (zero i iz).elim
  · intro p pw ih q qp x x' a b u v near
    exact ms_echo_step Z real left right lo hi slow pw qp u v near
      (ih x x' a b u v (fun i ip => near i ((qp i).mpr (.inl ip))))

include real fs clock left right disj cover lo hi in
theorem gh_martin_amalgamate_first_strategy {S : M.Domain} (strategy : M.IsSetFunctionFromTo J S I w) :
    ∃ T, M.IsSetFunctionFromTo J T I w ∧
      ∀ r x y, M.mem r R → Re_d J E r x → Re_d J O r y → Gm_follows_d J false w T r →
        ∃ v t, M.mem v R ∧ M.mem t R ∧ Re_d J O t y ∧ Re_d J E t v ∧ Gm_follows_d J true w S t ∧
          ∀ i, M.mem i w → ∀ d, Rd_entry_d i d y ↔ GhMSLaneRead (M:=M) L P x v i d := by
  obtain ⟨f,_,slow,opponent⟩ := gh_first_response_one_delay Z real fs clock strategy
  obtainₛ (point) F,Ff,Fr := ⟪x ∈ R ↦ y ∈ R | y ∈ R ∧ GhMSEcho(w,R,L,P,f,x,y,y)⟫ using J
  case total => exact fun _ xr => ms_echo_fixed Z real left right disj cover lo hi slow xr
  case unique =>
    intro x _ y y' h h'
    apply Fn0_d.ext_l Z.1 (fn0_of_function_l K ((real.2 y).mp h.1)) (fn0_of_function_l K ((real.2 y').mp h'.1))
    intro i iw
    obtain ⟨p,pi,pw⟩ := real.1.1.2 i iw
    obtain ⟨b,_,ib⟩ := ((real.2 y).mp h.1).2.2 i iw
    exact ⟨b,ib,ms_echo_fixed_cont Z real left right lo hi slow p pw x x y y' h.2 h'.2
      (fun _ _ _ e => e) i pi.predecessor_mem b ib⟩
  obtain ⟨T,fn,respond⟩ := gh_martin_real_response_strategy Z real fs clock (fn0_of_function_l K Ff) (by
    intro i iw x y x' y' xy xy' near j ji d
    have self := ((Fr x y).mp xy).2.2
    have self' := ((Fr x' y').mp xy').2.2
    exact ⟨ms_echo_fixed_cont Z real left right lo hi slow i iw x x' y y' self self'
        (fun p pi t => (near p pi t).mp) j ji d,
      ms_echo_fixed_cont Z real left right lo hi slow i iw x' x y' y self' self
        (fun p pi t => (near p pi t).mpr) j ji d⟩)
  refine ⟨T,fn,?_⟩
  intro r x y rr rx ry rule
  obtain ⟨_,_,v,vr,yv,law⟩ := (Fr x y).mp (respond r x y rr rx ry rule)
  obtain ⟨t,tr,ty,tv,rule'⟩ := opponent y v yv
  exact ⟨v,t,vr,tr,ty,tv,rule',law⟩

#print axioms gh_martin_delayed_fixed
#print axioms gh_martin_amalgamate_first_strategy

end UltimateL.Intro.RankMarker

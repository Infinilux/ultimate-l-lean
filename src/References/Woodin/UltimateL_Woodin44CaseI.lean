import UltimateL_Woodin44LocalClassRanks
import UltimateL_Woodin44ConstructibleHullMeasure

/-! Actual Chan--Jackson Theorem 3.2 Case I. We use finite-program
hulls and the internal fine countably complete AD measure instead of
Turing degrees. A hull's generators give the same L[p,d]; the least
OD[p] component-code is therefore a genuine common ordinal index.
All data, the comparison relation and its wellorder live in the
original ambient model N. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative
open Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Sealing UltimateL.Intro.Wadge
open UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
private theorem cj_eval_ordinal {S q p A : M.Domain} (tr : M.TransitiveSet S)
    (h : GhCjLocEval S q p A) : M.IsOrdinal q := by
  let L := relativeModel Z S
  let W := la_model_zf_l S Z tr
  obtain ⟨oq,op,oa,code⟩ := (gh_cj_local_eval_read Z tr).mp h
  let e : FullMap L M := ⟨Subtype.val,(la_inner_l Z tr).inj,(la_inner_l Z tr).full⟩
  have ord : L.IsOrdinal (⟨q,oq⟩ : L.Domain) :=
    code.elim fun _ h => od_eval_ordinal_l (kp_pair_l (ZF.modelsKP W)) W h.1
  exact (image_ordinal_kp_iff_l e.map e.inj e.full (ZF.modelsKP W) K).mp ord

include Z in
private theorem cj_eval_unique {S q p A B : M.Domain} (tr : M.TransitiveSet S)
    (h : GhCjLocEval S q p A) (g : GhCjLocEval S q p B) : A=B := by
  obtain ⟨oq,op,oa,code⟩ := (gh_cj_local_eval_read Z tr).mp h
  obtain ⟨oq',op',ob,code'⟩ := (gh_cj_local_eval_read Z tr).mp g
  let W := la_model_zf_l S Z tr
  exact congrArg Subtype.val (ob_eval_unique_l (kp_pair_l (ZF.modelsKP W)) W code code')

include Z in
/-- The same model given by two different generators has the same
canonical OD ordinal read, with the same fixed parameter p. -/
theorem gh_cj_eval_same_model {S T q p A : M.Domain} (st : M.TransitiveSet S)
    (tt : M.TransitiveSet T) (same : ∀ y, La_d S y ↔ La_d T y) :
    GhCjLocEval S q p A → GhCjLocEval T q p A := by
  intro h
  obtain ⟨oq,op,oa,code⟩ := (gh_cj_local_eval_read Z st).mp h
  let L := relativeModel Z S
  let L' := relativeModel Z T
  let W := la_model_zf_l S Z st
  let W' := la_model_zf_l T Z tt
  let j : L.Domain → L'.Domain := fun y => ⟨y.val,(same y.val).mp y.property⟩
  have onto : Function.Surjective j := fun y => ⟨⟨y.val,(same y.val).mpr y.property⟩,Subtype.ext rfl⟩
  let ρ : Env L 3 := ⟨fun i => [⟨A,oa⟩,⟨p,op⟩,⟨q,oq⟩].get i,fun _ => ⟨p,op⟩⟩
  have sat : Formula.satisfies ρ ghCjObEvalFormula := (ghCjObEvalFormula_read W ρ).mpr code
  have sat' := (formula_image_l j onto (fun _ _ => Iff.rfl) ghCjObEvalFormula ρ).mp sat
  have code' := (ghCjObEvalFormula_read W' (image_env_l j ρ)).mp sat'
  exact (gh_cj_local_eval_read Z tt).mpr ⟨(same q).mp oq,(same p).mp op,(same A).mp oa,code'⟩

attribute [local simp] ghCjLocEval_m_freeClosed
set_predicate GhCjCandidate / ghCjCandidate_m (w R N P o p H c q) in M using Z, Z.1, J :=
  ⟪∃ d, GhGenerates(w,R,N,P,o,d,H) ∧ ∃ T, GhCjSeed(p,d,T) ∧
    ∃ A, A ⊆ c ∧ (∃ y, y ∈ A) ∧ ghCjLocEval_sat_l(T,q,p,A)⟫

set_predicate GhCjLeastCode / ghCjLeastCode_m (w R N P o p H c q) in M using Z, Z.1, J :=
  ⟪(GhCjCandidate(w,R,N,P,o,p,H,c,q) ∧ ∀ r ∈ q, ¬ GhCjCandidate(w,R,N,P,o,p,H,c,r)) ∨
    ((∀ r, ¬ r ∈ q) ∧ ¬ ∃ r, GhCjCandidate(w,R,N,P,o,p,H,c,r))⟫

private theorem cj_candidate_ordinal {w R N P o p H c q : M.Domain}
    (h : GhCjCandidate Z w R N P o p H c q) : M.IsOrdinal q := by
  obtain ⟨d,gen,T,sd,A,sub,ne,code⟩ := h
  exact cj_eval_ordinal Z (show Seed (M:=M) p d T from sd).transitive code

private theorem cj_least_code_ordinal {w R N P o p H c q : M.Domain}
    (h : GhCjLeastCode Z w R N P o p H c q) : M.IsOrdinal q :=
  h.elim (fun t => cj_candidate_ordinal Z t.1) (fun t => Structure.IsOrdinal.of_no_members t.1)

private theorem cj_least_code_exists (w R N P o p H c : M.Domain) :
    ∃ q, GhCjLeastCode Z w R N P o p H c q := by
  by_cases h : ∃ q, GhCjCandidate Z w R N P o p H c q
  · obtain ⟨q,qr⟩ := h
    obtainₛ X,xr := ⟪r ∈ q | GhCjCandidate(w,R,N,P,o,p,H,c,r)⟫ using J
    by_cases ne : ∃ r, M.mem r X
    · obtain ⟨r,rx,least⟩ := KP.mem_minimal_exists_d K ne
      obtain ⟨rq,rc⟩ := (xr r).mp rx
      exact ⟨r,.inl ⟨rc,fun y yr yc => least y ((xr y).mpr
        ⟨(cj_candidate_ordinal Z qr).transitive r rq y yr,yc⟩) yr⟩⟩
    · exact ⟨q,.inl ⟨qr,fun r rq rc => ne ⟨r,(xr r).mpr ⟨rq,rc⟩⟩⟩⟩
  · obtain ⟨q,empty⟩ := KP.exists_empty K
    exact ⟨q,.inr ⟨empty,h⟩⟩

private theorem cj_least_code_unique {w R N P o p H c q r : M.Domain}
    (h : GhCjLeastCode Z w R N P o p H c q) (g : GhCjLeastCode Z w R N P o p H c r) :
    q=r := by
  rcases h with ⟨hq,hm⟩|⟨he,hn⟩ <;> rcases g with ⟨gr,gm⟩|⟨ge,gn⟩
  · rcases KP.ordinal_trichotomy_l K (cj_candidate_ordinal Z hq) (cj_candidate_ordinal Z gr) with eq|lt|gt
    · exact eq
    · exact (gm q lt hq).elim
    · exact (hm r gt gr).elim
  · exact (gn ⟨q,hq⟩).elim
  · exact (hn ⟨r,gr⟩).elim
  · exact Z.1.eq_of_same_members q r (fun x => iff_of_false (he x) (ge x))

/-- Genuine global local-model table: one least ordinal index for each
(hull, actual Q-class) key, including a harmless default off support. -/
theorem gh_cj_least_class_table (w R N P o p D C : M.Domain) :
    ∃ F η, GhCjOrdinalTable (M:=M) D C F η ∧
      ∀ H c q, GhCjRankAt F H c q ↔ M.mem H D ∧ M.mem c C ∧ GhCjLeastCode Z w R N P o p H c q := by
  obtainₛ X,x := ⟪D × C⟫ using J
  obtainₛ (via []) η,n := ⟪k ∈ X ↦ q | ∃ H ∈ D, ∃ c ∈ C, kpair0_sat_l(k,H,c) ∧
    GhCjLeastCode(w,R,N,P,o,p,H,c,q)⟫ using J
  case total =>
    intro k kX
    obtain ⟨H,hD,c,cC,kHc⟩ := (x k).mp kX
    obtain ⟨q,hq⟩ := cj_least_code_exists Z w R N P o p H c
    exact ⟨q,H,hD,c,cC,kHc,hq⟩
  case unique =>
    intro k _ q r h g
    obtain ⟨H,_,c,_,kp,h⟩ := h
    obtain ⟨H',_,c',_,kp',g⟩ := g
    obtain ⟨rfl,rfl⟩ := J.injective kp kp'
    exact cj_least_code_unique Z h g
  obtainₛ (point) F,ff,read := ⟪k ∈ X ↦ q ∈ η |
    ∃ H ∈ D, ∃ c ∈ C, kpair0_sat_l(k,H,c) ∧ GhCjLeastCode(w,R,N,P,o,p,H,c,q)⟫ using J
  case value =>
    intro k kX
    obtain ⟨H,hD,c,cC,kHc⟩ := (x k).mp kX
    obtain ⟨q,hq⟩ := cj_least_code_exists Z w R N P o p H c
    refine ⟨q,(n q).mpr ⟨k,kX,H,hD,c,cC,kHc,hq⟩,⟨H,hD,c,cC,kHc,hq⟩,?_⟩
    rintro r ⟨H',_,c',_,kp',g⟩
    obtain ⟨rfl,rfl⟩ := J.injective kHc kp'
    exact cj_least_code_unique Z hq g
  have law H c q : GhCjRankAt F H c q ↔ M.mem H D ∧ M.mem c C ∧ GhCjLeastCode Z w R N P o p H c q := by
    constructor
    · rintro ⟨k,kHc,kq⟩
      obtain ⟨_,H',hD,c',cC,kHc',qcode⟩ := (read k q).mp kq
      obtain ⟨rfl,rfl⟩ := J.injective kHc kHc'
      exact ⟨hD,cC,qcode⟩
    · rintro ⟨hD,cC,qcode⟩
      obtain ⟨k,kHc⟩ := J.total H c
      exact ⟨k,kHc,(read k q).mpr ⟨(x k).mpr ⟨H,hD,c,cC,kHc⟩,H,hD,c,cC,kHc,qcode⟩⟩
  refine ⟨F,η,⟨?_,?_,?_,?_⟩,law⟩
  · intro q qη
    obtain ⟨_,_,H,_,c,_,_,qc⟩ := (n q).mp qη
    exact cj_least_code_ordinal Z qc
  · intro H c q r h g
    exact cj_least_code_unique Z ((law H c q).mp h).2.2 ((law H c r).mp g).2.2
  · intro H hD c cC
    obtain ⟨k,kHc⟩ := J.total H c
    obtain ⟨q,qη,kq⟩ := ff.2.2 k ((x k).mpr ⟨H,hD,c,cC,kHc⟩)
    exact ⟨q,qη,k,kHc,kq⟩
  · rintro H c q ⟨k,_,kq⟩
    exact ff.output_mem_of_pairMember kq

/-- Exact Case I premise: every actual local real is contained in a
nonempty OD[p] homogeneous subset in the model with this real
generator. Global Q is read through the fixed infinity-Borel code
(by the separate actual packet truth bridge). -/
def GhCjCaseI (R Q p : M.Domain) : Prop :=
  ∀ d : M.Domain, M.mem d R → ∀ T, ∀ sd : Seed (M:=M) p d T,
    ∀ a : (relativeModel Z T).Domain, M.mem a.val R →
      ∃ A : (relativeModel Z T).Domain,
        Ob_d (⟨p,sd.contains_left Z⟩ : (relativeModel Z T).Domain) A ∧
        M.mem a.val A.val ∧ M.MemberSubset A.val R ∧
        ∀ b c, M.mem b A.val → M.mem c A.val → Rd_entry_d b c Q

/-- Case I of Woodin's equivalence relation dichotomy. It constructs
the actual wellorder of the full native quotient, using its one
fixed relation Q and the actual local OD covering hypothesis. -/
theorem gh_cj_caseI_quotient_order {w R Q p q C : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (eqv : Qt_equiv_d R Q) (quo : Qt_map_d R Q q C)
    (cover : GhCjCaseI Z R Q p) :
    ∃ O, M.IsSetCodedWellOrder J O C := by
  obtain ⟨N,P,o,D,U,pow,ow,oz,law,mu,cc,fine,⟨B,Bu,generated⟩,inside⟩ :=
    gh_cj_constructible_hull_measure Z real ad dc
  obtain ⟨F,η,tab,rank⟩ := gh_cj_least_class_table Z w R N P o p D C
  apply gh_cj_cone_class_order Z real.1 dc mu cc tab
  intro c b cC bC neq
  obtain ⟨x,xc⟩ := (quo.range c).mp cC
  obtain ⟨y,yb⟩ := (quo.range b).mp bC
  obtain ⟨xR,cclass⟩ := (quo.classes x c).mp xc
  obtain ⟨yR,bclass⟩ := (quo.classes y b).mp yb
  obtain ⟨X,xu,xhit⟩ := fine x xR
  obtain ⟨Y,yu,yhit⟩ := fine y yR
  obtain ⟨V,vu,vx,vy⟩ := mu.1.2.2.2 X Y xu yu
  obtain ⟨A,au,av,ab⟩ := mu.1.2.2.2 V B vu Bu
  refine ⟨A,au,fun H ah i j hi hj same => ?_⟩
  have xh := xhit H (vx H (av H ah))
  have yh := yhit H (vy H (av H ah))
  obtain ⟨d,gen⟩ := generated H (ab H ah)
  have dR := gen.2.1.1 d gen.1
  obtain ⟨T,sd⟩ := seed_exists Z p d
  let S := relativeModel Z T
  let W := la_model_zf_l T Z sd.transitive
  have hit (v c' : M.Domain) (vr : M.mem v R) (vh : M.mem v H)
      (cclass : Qt_class_d R Q v c') : ∃ k, GhCjCandidate Z w R N P o p H c' k := by
    let a : S.Domain := ⟨v,inside p d H T sd gen v vh⟩
    obtain ⟨B,od,contains,sub,hom⟩ := cover d dR T sd a vr
    obtain ⟨k,hk⟩ := (ob_code_l (kp_pair_l (ZF.modelsKP W)) W).mp od
    have code := (gh_cj_local_eval_read Z sd.transitive).mpr
      ⟨k.property,sd.contains_left Z,B.property,hk⟩
    exact ⟨k.val,d,gen,T,sd,B.val,fun z hz => (cclass z).mpr ⟨sub z hz,hom v z contains hz⟩,
      ⟨v,contains⟩,code⟩
  have ix := ((rank H c i).mp hi).2.2
  have jy := ((rank H b j).mp hj).2.2
  subst j
  obtain ⟨d1,g1,T1,s1,A1,a1,ne1,code1⟩ := (ix.resolve_right
    (fun h => h.2 (hit x c xR xh cclass))).1
  obtain ⟨d2,g2,T2,s2,A2,a2,ne2,code2⟩ := (jy.resolve_right
    (fun h => h.2 (hit y b yR yh bclass))).1
  have h1 : Seed (M:=M) p d1 T1 := s1
  have h2 : Seed (M:=M) p d2 T2 := s2
  have up1 : GhCjLocal (M:=M) p d1 d2 := (gh_cj_local_iff Z h1).mpr
    (inside p d1 H T1 h1 g1 d2 g2.1)
  have up2 : GhCjLocal (M:=M) p d2 d1 := (gh_cj_local_iff Z h2).mpr
    (inside p d2 H T2 h2 g2 d1 g1.1)
  have sameModel z : La_d T1 z ↔ La_d T2 z :=
    (gh_cj_local_iff Z h1).symm.trans
      (Iff.intro (gh_cj_local_nesting Z up2 z) (gh_cj_local_nesting Z up1 z) |>.trans
        (gh_cj_local_iff Z h2))
  have code1' := gh_cj_eval_same_model Z h1.transitive h2.transitive sameModel code1
  obtain rfl := cj_eval_unique Z h2.transitive code1' code2
  obtain ⟨z,za⟩ := ne1
  have zc := a1 z za
  have zb := a2 z za
  have xz := ((cclass z).mp zc).2
  have yz := ((bclass z).mp zb).2
  have xy : Rd_entry_d x y Q := eqv.trans x z y xz (eqv.symm y z yz)
  exact neq ((quo.kernel_l Z.1 eqv xc yb).mpr xy)

#print axioms gh_cj_eval_same_model
#print axioms gh_cj_least_class_table
#print axioms gh_cj_caseI_quotient_order
end UltimateL.Intro.RankMarker

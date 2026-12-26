import UltimateL_WoodinRemark44RealHull
import YesMetaZFC.Model.SetTheory.Internal.Collapse
import YesMetaZFC.Model.SetTheory.Embedding.PredicateTrace

/-! Inside a real-surjected elementary hull, the Mostowski image of
the actual powerset of the reals is its trace on the hull. Sets of
reals in the hull are fixed, not replaced with arbitrary names. -/
namespace UltimateL.Intro.Remark44.Bounded
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

/-- The collapse graph identifies the actual local powerset trace.
The argument uses a chart on the original small construction seed, not
a surjection onto the ambient powerset of the reals. -/
theorem real_hull_powerset_trace {ω R S F U A P u c C T f : M.Domain}
    (real : Baire_d I ω R) (trS : M.TransitiveSet S)
    (sfF : M.IsSetFunctionFromTo I F R S) (sfO : M.IsSetSurjectiveOnto I F R S)
    (trU : M.TransitiveSet U) (uL : ∀ y, M.mem y U → La_d S y)
    (powerset : M.IsPowerSetOf P R) (P_A : M.mem P A) (R_S : M.mem R S)
    (seed_A : M.MemberSubset S A) (aU : M.MemberSubset A U) (uA : M.mem u A)
    (aF : M.IsSetFunctionFromTo I f R A) (aO : M.IsSetSurjectiveOnto I f R A)
    (model : Smem_d I c U T) (codes : Scode_d I ω C) (cne : ∃ x, M.mem x C) :
    ∃ H B p j e V Γ h, M.MemberSubset A H ∧ M.TransitiveSet B ∧
      M.IsSetFunctionFromTo I h R B ∧ M.IsSetSurjectiveOnto I h R B ∧
      Smem_d I e B V ∧ Smap_d I ω e c B U j ∧ Mc_iso_d H B p ∧
      M.PairMember I Γ P j ∧ M.PairMember I R R j ∧
      (∀ x, M.mem x R → M.PairMember I x x j) ∧
      (∀ X, M.mem X Γ ↔ M.mem X H ∧ M.MemberSubset X R) := by
  obtain ⟨H,d,W,intoH,⟨g,gF,gO⟩,sub,el⟩ := real_elementary_hull_surj Z real trS sfF sfO model.1
    codes cne uL aU uA ⟨f,aF,aO⟩
  let K := ZF.models_kpi_l Z
  have seedH : M.MemberSubset S H := fun y hy => intoH y (seed_A y hy)
  obtain ⟨B,p,bTr,iso,graph⟩ := mc_collapse_l K
    ((selem_sigma1_sub_l I Z real.1 model sub el).extensional_l Z.1 trU)
  obtain ⟨e,V,j,memB,_,_,inv,elem⟩ := mc_smaps_l Z real.1 iso (smem_sub_l I model sub)
  have jF := elem.target_sub_l I Z.1 sub el
  have pB := iso.bijection_l (ZF.modelsKP Z)
  obtain ⟨Γ,ΓB,PΓ⟩ := pB.1.1.2.2 P (intoH P P_A)
  have fixed s (sS : M.mem s S) : M.PairMember I s s j := by
    obtain ⟨z,_,sz⟩ := pB.1.1.2.2 s (seedH s sS)
    have eq := mc_fixed_transitive_l K trS seedH sS ((graph s z).mp sz).2
    exact (inv s s).mpr (eq ▸ sz)
  have powerset_fixed {X Y : M.Domain} (subR : M.MemberSubset X R)
      (XY : M.PairMember I X Y p) : X = Y := by
    have subS : M.MemberSubset X S := fun x hx => trS R R_S x (subR x hx)
    exact mc_fixed_subset_l K trS seedH subS ((graph X Y).mp XY).2
  obtainₛ h,hF,hread := ⟪p ∘ g⟫ via gF,pB.1.1
  refine ⟨H,B,p,j,e,V,Γ,h,intoH,bTr,hF,?_,memB,jF,iso,(inv P Γ).mpr PΓ,fixed R R_S,
    (fun x hx => fixed x (trS R R_S x hx)),?_⟩
  · intro b hb
    obtain ⟨v,vH,vb⟩ := pB.2 b hb
    obtain ⟨r,rR,rv⟩ := gO v vH
    exact ⟨r,rR,(hread r b).mpr ⟨rR,v,rv,vb⟩⟩
  · intro X
    constructor
    · intro XΓ
      have XB := bTr Γ ΓB X XΓ
      obtain ⟨Y,YH,YX⟩ := pB.2 X XB
      have YP := (iso.member Y P X Γ YX PΓ).mpr XΓ
      have subR := (powerset Y).mp YP
      have eq := powerset_fixed subR YX
      exact ⟨eq ▸ YH,eq ▸ subR⟩
    · rintro ⟨XH,subR⟩
      obtain ⟨Y,_,XY⟩ := pB.1.1.2.2 X XH
      have eq := powerset_fixed subR XY
      exact eq.symm ▸ (iso.member X P Y Γ XY PΓ).mp ((powerset X).mpr subR)

/-- The collapse really fixes each set of reals on the trace, not only
each individual real. -/
theorem powerset_trace_set_fixed {ω R U B H p j c e T V Γ : M.Domain}
    (real : Baire_d I ω R) (trB : M.TransitiveSet B)
    (source : Smem_d I e B V) (target : Smem_d I c U T)
    (elem : Smap_d I ω e c B U j)
    (rfix : ∀ r, M.mem r R → M.PairMember I r r j)
    (trace : ∀ X, M.mem X Γ ↔ M.mem X H ∧ M.MemberSubset X R)
    (inv : ∀ x y, M.PairMember I y x j ↔ Rd_entry_d x y p)
    (iso : Mc_iso_d H B p) :
    ∀ X, M.mem X Γ → M.PairMember I X X j := by
  intro X XΓ
  obtain ⟨XH,xr⟩ := (trace X).mp XΓ
  obtain ⟨Y,YB,XY⟩ := iso.function.2.1 X XH
  have YX := (inv X Y).mpr XY
  have subY : M.MemberSubset Y R := by
    intro y hy
    have yB := trB Y YB y hy
    obtain ⟨y',_,yy⟩ := elem.1.1.2.2 y yB
    have y'X := (elem.member_l I Z real.1 source target yy YX).mp hy
    have y'R := xr y' y'X
    have eq := elem.1.2 y y' y' yy (rfix y' y'R)
    exact eq.symm ▸ y'R
  have eq : X = Y := Z.1.eq_of_same_members X Y fun y =>
    ⟨fun hy => (elem.member_l I Z real.1 source target (rfix y (xr y hy)) YX).mpr hy,
      fun hy => (elem.member_l I Z real.1 source target (rfix y (subY y hy)) YX).mp hy⟩
  exact eq ▸ YX

def traceRuleEnv {N : Structure.{u}} (r R A y : N.Domain) : Env N 4 :=
  ⟨Fin.cases y (Fin.cases A (Fin.cases r (fun _ => R))), fun _ => R⟩

private def traceSepEnv {N : Structure.{u}} (r R A P : N.Domain) : Env N 4 :=
  ⟨Fin.cases P (Fin.cases R (Fin.cases r (fun _ => A))),fun _ => R⟩

private def traceSepArgs : Fin 4 → Term 6 := [.newest,.bound 5,.bound 4,.bound 3].get

private def traceSepFormula (φ : Formula 1 4) : Formula 1 4 :=
  .existsMem .newest (.forallMem (.bound 2) (.iff (.mem .newest (.bound 1)) (φ.bind traceSepArgs)))

omit Z in
private theorem traceSep_closed (φ : Formula 1 4) (cl : φ.FreeClosed) :
    (traceSepFormula φ).FreeClosed := by
  have bind : (φ.bind traceSepArgs).FreeClosed :=
    (Definitional.Formula.freeClosed_bind_iff_of_closed traceSepArgs
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))) _).mpr cl
  exact (Formula.existsMem_freeClosed ..).mpr
    ⟨rfl,(Formula.forallMem_freeClosed ..).mpr ⟨rfl,⟨⟨rfl,rfl⟩,bind⟩⟩⟩

omit Z in
private theorem traceSep_sat {N : Structure.{u}} (φ : Formula 1 4) (cl : φ.FreeClosed)
    (r R A P : N.Domain) :
    Formula.satisfies (traceSepEnv r R A P) (traceSepFormula φ) ↔
      ∃ Y, N.mem Y P ∧ ∀ y, N.mem y R → (N.mem y Y ↔ Formula.satisfies (traceRuleEnv r R A y) φ) := by
  simp only [traceSepFormula, Formula.satisfies_existsMem_iff,
    Formula.satisfies_forallMem_iff, Formula.satisfies_iff_iff, Formula.satisfies_mem_iff]
  change (∃ Y, N.mem Y P ∧ ∀ y, N.mem y R →
    (N.mem y Y ↔ Formula.satisfies (((traceSepEnv r R A P).push Y).push y) (φ.bind traceSepArgs))) ↔ _
  apply exists_congr
  intro Y
  apply and_congr_right
  intro _
  apply forall_congr'
  intro y
  apply imp_congr_right
  intro _
  apply iff_congr Iff.rfl
  rw [Formula.satisfies_bind]
  exact Formula.closed_env_l φ cl (funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))))

omit Z in
private theorem native_trace_rule {X : M.Domain} (trX : M.TransitiveSet X)
    (ne : Nonempty {x : M.Domain // M.mem x X})
    {φ : Formula 1 4} (cl : φ.FreeClosed) (hd : φ.IsDelta0)
    (r R A y : (rt_model_l X ne).Domain) :
    Formula.satisfies (traceRuleEnv r R A y) φ ↔ Formula.satisfies (traceRuleEnv r.val R.val A.val y.val) φ := by
  exact (rt_model_delta_l trX ne hd (traceRuleEnv r R A y)).trans
    (Formula.closed_env_l φ cl (funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))))

/-- The trace is closed under any fixed bounded comprehension in the
real parameters preserved by the genuine elementary collapse. In
particular a real-coded preimage rule can be checked entirely on the
reals; no external choice of sets of reals is supplied. -/
theorem powerset_trace_bounded_comprehension {ω R U B c e T V j P Γ A r : M.Domain}
    (hω : M.IsOmega ω) (trU : M.TransitiveSet U) (trB : M.TransitiveSet B)
    (source : Smem_d I e B V) (target : Smem_d I c U T)
    (elem : Smap_d I ω e c B U j)
    (pΓ : M.PairMember I Γ P j) (rr : M.PairMember I r r j)
    (RR : M.PairMember I R R j) (aA : M.PairMember I A A j)
    (φ : Formula 1 4) (cl : φ.FreeClosed) (hd : φ.IsDelta0)
    (big : ∃ Y, M.mem Y P ∧ ∀ y, M.mem y R →
      (M.mem y Y ↔ Formula.satisfies (traceRuleEnv r R A y) φ)) :
    ∃ Y, M.mem Y Γ ∧ ∀ y, M.mem y R →
      (M.mem y Y ↔ Formula.satisfies (traceRuleEnv r R A y) φ) := by
  have xB {x y} (xy : M.PairMember I x y j) := elem.1.1.input_mem_of_pairMember xy
  have yU {x y} (xy : M.PairMember I x y j) := elem.1.1.output_mem_of_pairMember xy
  let nb : Nonempty {x // M.mem x B} := ⟨⟨Γ,xB pΓ⟩⟩
  let nu : Nonempty {x // M.mem x U} := ⟨⟨P,yU pΓ⟩⟩
  let rB : (rt_model_l B nb).Domain := ⟨r,xB rr⟩
  let RB : (rt_model_l B nb).Domain := ⟨R,xB RR⟩
  let AB : (rt_model_l B nb).Domain := ⟨A,xB aA⟩
  let GB : (rt_model_l B nb).Domain := ⟨Γ,xB pΓ⟩
  let rU : (rt_model_l U nu).Domain := ⟨r,yU rr⟩
  let RU : (rt_model_l U nu).Domain := ⟨R,yU RR⟩
  let AU : (rt_model_l U nu).Domain := ⟨A,yU aA⟩
  let PU : (rt_model_l U nu).Domain := ⟨P,yU pΓ⟩
  let ρ := traceSepEnv rB RB AB GB
  let η := traceSepEnv rU RU AU PU
  have trans := (smem_formula_l I source nb _ ρ).trans
    ((smap_source_l I Z hω source.1 target.1 elem _ (traceSep_closed φ cl)
      ⟨ρ.bound,ρ.free⟩ ⟨η.bound,η.free⟩ (Fin.cases pΓ (Fin.cases RR (Fin.cases rr (fun _ => aA))))).trans
      (smem_formula_l I target nu _ η).symm)
  have hU : Formula.satisfies η (traceSepFormula φ) := by
    obtain ⟨Y,YP,rule⟩ := big
    apply (traceSep_sat φ cl rU RU AU PU).mpr
    refine ⟨⟨Y,trU P (yU pΓ) Y YP⟩,YP,fun y hy => (rule y.val hy).trans ?_⟩
    exact (native_trace_rule trU nu cl hd rU RU AU y).symm
  obtain ⟨Y,YΓ,rule⟩ := (traceSep_sat φ cl rB RB AB GB).mp (trans.mpr hU)
  refine ⟨Y.val,YΓ,fun y hy => ?_⟩
  let z : (rt_model_l B nb).Domain := ⟨y,trB R (xB RR) y hy⟩
  exact (rule z hy).trans (native_trace_rule trB nb cl hd rB RB AB z)

/-- The actual trace includes the complement of every represented set
of reals. -/
theorem powerset_trace_complements {ω R U B c e T V j P Γ A : M.Domain}
    (hω : M.IsOmega ω) (trU : M.TransitiveSet U) (trB : M.TransitiveSet B)
    (source : Smem_d I e B V) (target : Smem_d I c U T)
    (elem : Smap_d I ω e c B U j)
    (powerset : M.IsPowerSetOf P R) (pΓ : M.PairMember I Γ P j)
    (RR : M.PairMember I R R j) (aA : M.PairMember I A A j) :
    ∃ Y, M.mem Y Γ ∧ ∀ y, M.mem y R → (M.mem y Y ↔ ¬ M.mem y A) := by
  let ψ : Formula 1 4 := .neg (.mem .newest (.bound 1))
  have read y : Formula.satisfies (traceRuleEnv R R A y) ψ ↔ ¬ M.mem y A := by
    simp only [ψ,Formula.satisfies_neg_iff,Formula.satisfies_mem_iff]
    rfl
  obtainₛ Y, hit := ⟪y ∈ R | y ∉ A⟫
  have yp := powerset Y |>.mpr (fun y hy => ((hit y).mp hy).1)
  have big : ∃ Y, M.mem Y P ∧ ∀ y, M.mem y R →
        (M.mem y Y ↔ Formula.satisfies (traceRuleEnv R R A y) ψ) :=
    ⟨Y,yp,fun y hy => (hit y).trans ((and_iff_right hy).trans (read y).symm)⟩
  obtain ⟨W,hW,law⟩ := powerset_trace_bounded_comprehension Z hω trU trB source target elem
    pΓ RR RR aA ψ (show ψ.FreeClosed from ⟨rfl,rfl⟩) (.neg (.mem _ _)) big
  exact ⟨W,hW,fun y hy => (law y hy).trans (read y)⟩

private def preimageTraceArgs : Fin 4 → Term 5 := [.bound 1,.newest,.bound 3,.bound 4].get

private def preimageTraceRule (φ : Formula 1 4) : Formula 1 4 :=
  .existsMem (.bound 3) (.conj (.mem .newest (.bound 2)) (φ.bind preimageTraceArgs))

omit Z in
private theorem preimageTraceRule_closed (φ : Formula 1 4) (cl : φ.FreeClosed) :
    (preimageTraceRule φ).FreeClosed := by
  have hd := (Definitional.Formula.freeClosed_bind_iff_of_closed preimageTraceArgs
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))) φ).mpr cl
  exact (Formula.existsMem_freeClosed ..).mpr ⟨rfl,⟨⟨rfl,rfl⟩,hd⟩⟩

omit Z in
private theorem preimageTraceRule_sat (φ : Formula 1 4) (cl : φ.FreeClosed) {r R A x : M.Domain} :
    Formula.satisfies (traceRuleEnv r R A x) (preimageTraceRule φ) ↔
      ∃ y, M.mem y R ∧ M.mem y A ∧ Formula.satisfies (traceRuleEnv r R y x) φ := by
  simp only [preimageTraceRule, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
    Formula.satisfies_mem_iff]
  change (∃ y, M.mem y R ∧ M.mem y A ∧
    Formula.satisfies ((traceRuleEnv r R A x).push y) (φ.bind preimageTraceArgs)) ↔ _
  apply exists_congr
  intro y
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  rw [Formula.satisfies_bind]
  exact Formula.closed_env_l φ cl (funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))))

/-- A genuine bounded real code for a graph is enough for closure of
the trace under that graph's inverse images. The relation need not be
assumed or chosen to be ordinal definable. -/
theorem powerset_trace_coded_preimages {ω R U B c e T V j P Γ A r f : M.Domain}
    (hω : M.IsOmega ω) (trU : M.TransitiveSet U) (trB : M.TransitiveSet B)
    (source : Smem_d I e B V) (target : Smem_d I c U T)
    (elem : Smap_d I ω e c B U j)
    (powerset : M.IsPowerSetOf P R) (pΓ : M.PairMember I Γ P j)
    (rr : M.PairMember I r r j) (RR : M.PairMember I R R j) (aA : M.PairMember I A A j)
    (φ : Formula 1 4) (cl : φ.FreeClosed) (hd : φ.IsDelta0)
    (code : ∀ x, M.mem x R → ∀ y, M.mem y R →
      (Formula.satisfies (traceRuleEnv r R y x) φ ↔ M.PairMember I x y f)) :
    ∃ Y, M.mem Y Γ ∧ ∀ x, M.mem x R →
      (M.mem x Y ↔ ∃ y, M.mem y R ∧ M.mem y A ∧ M.PairMember I x y f) := by
  have reads x (hx : M.mem x R) := (preimageTraceRule_sat φ cl (x := x) (r := r) (R := R) (A := A)).trans
    (exists_congr fun y => and_congr_right fun hy => and_congr_right fun _ => code x hx y hy)
  obtainₛ Y, hit := ⟪x ∈ R | ∃ y ∈ R, y ∈ A ∧ rd_entry0_sat_l(x,y,f)⟫
  have yp := powerset Y |>.mpr (fun y hy => ((hit y).mp hy).1)
  have big : ∃ Y, M.mem Y P ∧ ∀ x, M.mem x R →
      (M.mem x Y ↔ Formula.satisfies (traceRuleEnv r R A x) (preimageTraceRule φ)) :=
    ⟨Y,yp,fun x hx => (hit x).trans ((and_iff_right hx).trans (reads x hx).symm)⟩
  obtain ⟨W,hW,law⟩ := powerset_trace_bounded_comprehension Z hω trU trB source target elem
    pΓ rr RR aA (preimageTraceRule φ) (preimageTraceRule_closed φ cl)
      (.existsMem _ (.conj (.mem _ _) (hd.bind_l _))) big
  exact ⟨W,hW,fun x hx => (law x hx).trans (reads x hx)⟩

end UltimateL.Intro.Remark44.Bounded


import UltimateL_WoodinGHNormIntrinsicWitness
import UltimateL_WoodinGHSteelSoundChart

/-! The sound scale-candidate test is a real matrix for the actual
named transitive chart. It checks the stage's genuine tree predicate
and directly verifies a source witness for every projected real.
The only unbounded set quantifier is over the real-named chart. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

private theorem steel_st_params_delta {n d} (q : Term d) (v : Fin n → Term d) :
    (st_params_m q v).IsDelta0 := by
  induction n with
  | zero => exact .truth
  | succ n ih => exact .conj (.mem _ _) (ih (fun i => v i.succ))

private theorem steel_st_delta {n d} (χ : Formula 1 n) (q : Term d) (v : Fin n → Term d) :
    (st_m χ q v).IsDelta0 :=
  .conj (.existsMem _ .truth) (.conj (steel_st_params_delta q v) (st_rel_delta_l ..))

-- Slots R,D,t,u,x,f,g, where u is the tested real and x,f,g are fixed.
private def currentArgs : Fin 3 → Term 7 := fun i=>[.bound 3,.bound 5,.bound 2].get i
private def soundArgs : Fin 3 → Term 8 := fun i=>[.newest,.bound 6,.bound 3].get i
private def witnessArgs : Fin 4 → Term 9 := fun i=>[.bound 1,.bound 6,.bound 7,.bound 8].get i

noncomputable def ghSteelSoundCandidate_m (χ : Formula 1 3) (φ : Rt_form_m 4) : Formula 1 7 :=
  .conj (st_m χ (.bound 1) currentArgs)
    (.forallE (.imp (.mem .newest (.bound 1))
      (.imp (st_m χ (.bound 2) soundArgs)
        (.existsE (.conj (Formula.subset .newest (.bound 2))
          (rt_lower_m φ .newest (.bound 2) witnessArgs))))))

theorem gh_steel_sound_candidate_closed (χ : Formula 1 3) (cl : χ.FreeClosed) (φ : Rt_form_m 4) :
    (ghSteelSoundCandidate_m χ φ).FreeClosed :=
  ⟨st_closed_l χ cl _ _ rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0)))),
    ⟨rfl,rfl⟩,st_closed_l χ cl _ _ rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0)))),
    (Formula.subset_freeClosed_iff ..).mpr ⟨rfl,rfl⟩,
    rt_lower_closed_l φ .newest (.bound 2) witnessArgs rfl rfl
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0)))))⟩

include Z in
set_option maxHeartbeats 3000000 in
/-- Chart-relative first-order truth for a real-coded transitive
chart, without assuming that the formula is Δ₀ in the ambient N.
Quantifiers are over the actual named chart only. -/
theorem gh_steel_raw_chart_truth {w R f g C L G : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (raw : GhNormChartBase (M:=M) w R f g C L G)
    {n m} (ψ : Formula 1 n) (cl : ψ.FreeClosed)
    (p q : Fin m) (slots : Fin n → Fin m) (v : Fin m → M.Domain) (vals : Fin n → M.Domain)
    (vf : v p=f) (vg : v q=g) (vr : ∀ i, M.mem (v (slots i)) R)
    (names : ∀ i, Rd_entry_d (v (slots i)) (vals i) G) :
    Rt_truth_d L R (gh_real_raw_t ψ cl p q slots) v ↔ St_d C ψ vals := by
  obtain ⟨sub,tr,Q,wc,read,edge,anc⟩ := raw
  have fr := (real.2 f).mpr (fn0_function_l K idx.fst)
  let hne : ∃ y, M.mem y R := ⟨f,fr⟩
  obtain ⟨z,zc,_⟩ := wc.function.2.1 f fr
  let cn : Nonempty {y // M.mem y C} := ⟨⟨z,zc⟩⟩
  obtain ⟨j,jedge,_,jt⟩ := collapse_formula Z hne wc (gh_forward_congr Z wc edge) cn
  let O := smdl_structure_l J (R:=Q) hne
  let η : Env O n := ⟨fun i => ⟨v (slots i),vr i⟩,fun _=>⟨f,fr⟩⟩
  let ρ := image_env_l j η
  have eq i : (ρ.bound i).val = vals i :=
    (fn0_function_l K wc.function).1.2 _ _ _ (jedge (η.bound i)) (names i)
  have sat : Formula.satisfies ρ ψ ↔ St_d C ψ vals := by
    constructor
    · exact fun h=>⟨cn,ρ,eq,h⟩
    · rintro ⟨cn',ρ',same,h⟩
      have e : cn'=cn := Subsingleton.elim _ _
      subst cn'
      exact (Formula.closed_env_l ψ cl (funext fun i=>Subtype.ext ((same i).trans (eq i).symm))).mp h
  exact (gh_real_raw_truth Z real idx sub read hne ψ cl p q slots v vf vg η (fun _=>rfl)).trans
    ((jt ψ η).trans sat)

include Z in
set_option maxHeartbeats 3500000 in
/-- In a genuine same-real chart, the source matrix in the
candidate's soundness test has its actual original truth. -/
theorem gh_steel_sound_candidate_exact {R C D t u x f g : M.Domain}
    (tr : M.TransitiveSet C) (rc : M.mem R C) (dc : M.mem D C) (tc : M.mem t C)
    (uc : M.mem u C) (xc : M.mem x C) (fc : M.mem f C) (gc : M.mem g C)
    (χ : Formula 1 3) (cl : χ.FreeClosed) (φ : Rt_form_m 4) :
    St_d C (ghSteelSoundCandidate_m χ φ) (fun i=>[R,D,t,u,x,f,g].get i) ↔
      St_d D χ (fun i=>[u,f,t].get i) ∧
        ∀ y, M.mem y R → St_d D χ (fun i=>[y,f,t].get i) →
          ∃ B, M.mem B C ∧ M.MemberSubset B R ∧ Rt_truth_d B R φ (fun i=>[y,x,f,g].get i) := by
  let ne : Nonempty {a // M.mem a C} := ⟨⟨R,rc⟩⟩
  let N := rt_model_l C ne
  let η : Env N 7 := ⟨fun i=>[(⟨R,rc⟩:N.Domain),⟨D,dc⟩,⟨t,tc⟩,⟨u,uc⟩,⟨x,xc⟩,⟨f,fc⟩,⟨g,gc⟩].get i,
    fun _=>⟨R,rc⟩⟩
  have eqη : (fun i => (η.bound i).val) = fun i : Fin 7=>[R,D,t,u,x,f,g].get i :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (fun i=>i.elim0))))))))
  have envRead : St_d C (ghSteelSoundCandidate_m χ φ) (fun i=>[R,D,t,u,x,f,g].get i) ↔
      Formula.satisfies η (ghSteelSoundCandidate_m χ φ) := by
    constructor
    · rintro ⟨ne',η',same,h⟩
      have en : ne'=ne := Subsingleton.elim _ _
      subst ne'
      exact (Formula.closed_env_l (ghSteelSoundCandidate_m χ φ) (gh_steel_sound_candidate_closed χ cl φ)
        (funext fun i=>Subtype.ext ((same i).trans (congrFun eqη i).symm))).mp h
    · exact fun h=>⟨ne,η,congrFun eqη,h⟩
  have positive : Formula.satisfies η (st_m χ (.bound 1) currentArgs) ↔ St_d D χ (fun i=>[u,f,t].get i) := by
    refine (rt_model_delta_l tr ne (steel_st_delta χ (.bound 1) currentArgs) η).trans ?_
    have eq : (fun i => (currentArgs i).eval (image_env_l (fun a : N.Domain=>a.val) η)) = fun i => [u,f,t].get i :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0))))
    exact (st_sat_l χ cl (image_env_l (fun a : N.Domain=>a.val) η) (.bound 1) currentArgs).trans (Iff.of_eq (congrArg (St_d D χ) eq))
  have source (y : N.Domain) : Formula.satisfies (η.push y) (st_m χ (.bound 2) soundArgs) ↔
      St_d D χ (fun i=>[y.val,f,t].get i) := by
    refine (rt_model_delta_l tr ne (steel_st_delta χ (.bound 2) soundArgs) _).trans ?_
    have eq : (fun i => (soundArgs i).eval (image_env_l (fun a : N.Domain=>a.val) (η.push y))) = fun i => [y.val,f,t].get i :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0))))
    exact (st_sat_l χ cl (image_env_l (fun a : N.Domain=>a.val) (η.push y)) (.bound 2) soundArgs).trans (Iff.of_eq (congrArg (St_d D χ) eq))
  have witness (y B : N.Domain) : Formula.satisfies ((η.push y).push B)
      (.conj (Formula.subset .newest (.bound 2)) (rt_lower_m φ .newest (.bound 2) witnessArgs)) ↔
      M.MemberSubset B.val R ∧ Rt_truth_d B.val R φ (fun i=>[y.val,x,f,g].get i) := by
    refine (rt_model_delta_l tr ne (.conj (.atom ..) (rt_lower_delta_l ..)) _).trans ?_
    simp only [Formula.satisfies_conj_iff,rt_lower_sat_l Z.1]
    have eq : (fun i => (witnessArgs i).eval (image_env_l (fun a : N.Domain=>a.val) ((η.push y).push B))) =
        fun i => [y.val,x,f,g].get i :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0)))))
    exact and_congr Iff.rfl (Iff.of_eq (congrArg (Rt_truth_d B.val R φ) eq))
  refine envRead.trans ?_
  simp only [ghSteelSoundCandidate_m,Formula.satisfies_conj_iff,Formula.satisfies_forall_iff,
    Formula.satisfies_imp_iff,Formula.satisfies_mem_iff,Formula.satisfies_exists_iff]
  constructor
  · rintro ⟨pos,all⟩
    refine ⟨positive.mp pos,?_⟩
    intro y yr hy
    let y' : N.Domain := ⟨y,tr R rc y yr⟩
    obtain ⟨B,pass⟩ := all y' yr ((source y').mpr hy)
    exact ⟨B.val,B.property,(witness y' B).mp pass⟩
  · rintro ⟨pos,all⟩
    refine ⟨positive.mpr pos,?_⟩
    intro y yr hy
    obtain ⟨B,bc,pass⟩ := all y.val yr ((source y).mp hy)
    exact ⟨⟨B,bc⟩,(witness y ⟨B,bc⟩).mpr pass⟩

noncomputable def ghSteelSoundCandidate_t {m} (χ : Formula 1 3) (cl : χ.FreeClosed)
    (φ : Rt_form_m 4) (p q : Fin m) (slots : Fin 7 → Fin m) : Rt_form_m m :=
  gh_real_raw_t (ghSteelSoundCandidate_m χ φ) (gh_steel_sound_candidate_closed χ cl φ) p q slots

include Z in
theorem gh_steel_sound_candidate_real {w R f g C L G D t u x : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (raw : GhNormChartBase (M:=M) w R f g C L G)
    (χ : Formula 1 3) (cl : χ.FreeClosed) (φ : Rt_form_m 4)
    {m} (p q : Fin m) (slots : Fin 7→Fin m) (v : Fin m→M.Domain)
    (vf : v p=f) (vg : v q=g) (vr : ∀ i,M.mem (v (slots i)) R)
    (names : ∀ i, Rd_entry_d (v (slots i)) ([R,D,t,u,x,f,g].get i) G) :
    Rt_truth_d L R (ghSteelSoundCandidate_t χ cl φ p q slots) v ↔
      St_d D χ (fun i=>[u,f,t].get i) ∧
        ∀ y, M.mem y R → St_d D χ (fun i=>[y,f,t].get i) →
          ∃ B, M.mem B C ∧ M.MemberSubset B R ∧ Rt_truth_d B R φ (fun i=>[y,x,f,g].get i) := by
  have data := raw
  obtain ⟨_,tr,_,wc,_,_,_⟩ := data
  have mem i := wc.function.bound_l (names i)
  exact (gh_steel_raw_chart_truth Z real idx raw _ _ p q slots v _ vf vg vr names).trans
    (gh_steel_sound_candidate_exact Z tr (mem 0).2 (mem 1).2 (mem 2).2 (mem 3).2
      (mem 4).2 (mem 5).2 (mem 6).2 χ cl φ)

#print axioms gh_steel_raw_chart_truth
#print axioms gh_steel_sound_candidate_real
end UltimateL.Intro.RankMarker

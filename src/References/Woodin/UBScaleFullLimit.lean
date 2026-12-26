import UBScaleNormGraph
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_option maxHeartbeats 4000000 in
include Z in
/-- The usual scale limit axiom in actual ORDINAL values. For every
internal convergent sequence in B on which each norm is eventually
constant, its limiting real is in B, and each norm at that limit is
at most its eventual value. -/
theorem actual_ordinary_scale_limit {w Λ Y F T B A x : M.Domain}
    (hw : M.IsOmega w) (oΛ : M.IsOrdinal Λ)
    (pair : M.IsCartesianProduct I Y w Λ) (fs : Fseq_space_d I w Y F)
    (readB : ∀ y, Fn0_d w w y → (Tp_projection_d I w w Y F T y ↔ M.mem y B))
    (realB : ∀ y, M.mem y B → Fn0_d w w y)
    (seq : Fn0_d w B A) (fx : Fn0_d w w x)
    (conv : ∀ n, M.mem n w → ∃ m, M.mem m w ∧ ∀ i, M.mem i w → ¬ M.mem i m →
      ∀ y, Rd_entry_d i y A → PrefixAgreement n w x y)
    (stable : ∀ n, M.mem n w → ∃ m, M.mem m w ∧
      ∀ i, M.mem i w → ¬ M.mem i m → ∀ j, M.mem j w → ¬ M.mem j m →
        ∀ y z a b, Rd_entry_d i y A → Rd_entry_d j z A →
          NormValue Z w Λ Y F T n y a → NormValue Z w Λ Y F T n z b → a=b) :
    M.mem x B ∧ ∀ n, M.mem n w → ∃ m, M.mem m w ∧
      ∀ i, M.mem i w → ¬ M.mem i m → ∀ y a b, Rd_entry_d i y A →
        NormValue Z w Λ Y F T n x a → NormValue Z w Λ Y F T n y b →
        (a=b ∨ M.mem a b) := by
  have read' y (yB : M.mem y B) : Tp_projection_d I w w Y F T y := (readB y (realB y yB)).mpr yB
  have prefixStable n (nw : M.mem n w) : ∃ m, M.mem m w ∧
      ∀ i, M.mem i w → ¬ M.mem i m → ∀ j, M.mem j w → ¬ M.mem j m →
        ∀ y z g h, Rd_entry_d i y A → Rd_entry_d j z A →
          LeastRight Z w Λ Y F T y g → LeastRight Z w Λ Y F T z h → PrefixAgreement n Λ g h := by
    obtain ⟨m,mw,st⟩ := stable n nw
    refine ⟨m,mw,fun i iw im j jw jm y z g h iy jz lg lh=>?_⟩
    obtain ⟨a,na⟩ := norm_value_exists Z hw oΛ nw pair fs (read' y (seq.bound_l iy).2)
    obtain ⟨b,nb⟩ := norm_value_exists Z hw oΛ nw pair fs (read' z (seq.bound_l jz).2)
    exact (norm_equal_prefix Z hw oΛ pair na nb lg lh).mp (st i iw im j jw jm y z a b iy jz na nb)
  obtain ⟨h,hf,eventual,p,f,pl,rf,le⟩ := actual_stable_prefix_limit Z hw oΛ pair fs read' seq fx conv prefixStable
  have xB := (readB x fx).mp ⟨p,pl.1⟩
  refine ⟨xB,fun n nw=>?_⟩
  obtain ⟨m,mw,st⟩ := prefixStable n nw
  refine ⟨m,mw,fun i iw im y a b iy na nb=>?_⟩
  obtain ⟨g,lg⟩ := least_right_exists Z hw oΛ pair fs (read' y (seq.bound_l iy).2)
  have ag : PrefixAgreement n Λ h g := by
    intro k kn v vΛ kv
    obtain ⟨m',mw',ev⟩ := eventual k v kv
    rcases (hw.isOrdinal K).compare_eq_l Z.1 mw mw' with eq | lt | gt
    · subst m'
      obtain ⟨z,zB,jz⟩ := seq.2.1 m mw
      obtain ⟨f',lf'⟩ := least_right_exists Z hw oΛ pair fs (read' z zB)
      have jn := KP.mem_irrefl_d K m
      exact st m mw jn i iw im z y f' g jz iy lf' lg k kn v vΛ (ev m mw jn z f' jz lf')
    · have never : ¬ M.mem m' m := fun h=>KP.mem_irrefl_d K m'
        (((hw.isOrdinal K).mem mw').transitive m lt m' h)
      obtain ⟨z,zB,jz⟩ := seq.2.1 m' mw'
      obtain ⟨f',lf'⟩ := least_right_exists Z hw oΛ pair fs (read' z zB)
      exact st m' mw' never i iw im z y f' g jz iy lf' lg k kn v vΛ
        (ev m' mw' (KP.mem_irrefl_d K m') z f' jz lf')
    · have never : ¬ M.mem m m' := fun h=>KP.mem_irrefl_d K m
        (((hw.isOrdinal K).mem mw).transitive m' gt m h)
      obtain ⟨z,zB,jz⟩ := seq.2.1 m mw
      obtain ⟨f',lf'⟩ := least_right_exists Z hw oΛ pair fs (read' z zB)
      exact st m mw (KP.mem_irrefl_d K m) i iw im z y f' g jz iy lf' lg k kn v vΛ
        (ev m mw never z f' jz lf')
  have lex : LexPrefixLE n Λ f g :=
    lex_prefix_le_transfer ((hw.isOrdinal K).mem nw) (fun _ _ _ _ h=>h) (fun _ _ _ _ h=>h) ag (le n nw)
  obtain ⟨q,ql,rg⟩ := lg
  exact (norm_values_read Z hw oΛ nw pair na nb).mp ⟨nw,p,q,f,g,pl,ql,rf,rg,lex⟩

#print axioms actual_ordinary_scale_limit
end UltimateL.HODSeat.UBScaleSource

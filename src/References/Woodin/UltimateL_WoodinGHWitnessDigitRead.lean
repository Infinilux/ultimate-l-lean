import UltimateL_WoodinGHWitnessDigitBound

/-! Turn separate certificates of the entries into a single formula
with an ordinal parameter. No satisfaction tape for a full rank is
used by this decoder. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

local_alias "P₀" => ZF.models_kpi_l Z
variable {w R κ A S U Y α X B D F V i T C E q x : M.Domain}
    (real : Baire_d J w R) (wk : M.mem w κ) (reg : M.IsRegularCardinal J κ)
    (ar : M.MemberSubset A R) (seed : Seed (M:=M) A R S)
    (ju : Ja_d (M:=M) S κ U) (ty : M.TransitiveSet Y) (uy : M.MemberSubset U Y)

variable (ψ : Formula 1 3) (cl : ψ.FreeClosed) (dl : ψ.IsDelta0)
local_alias "Pat" => (⟨Definitional.ClosedFormula.of_open ψ cl⟩ : BinarySchema 1)

variable (φ : BinarySchema 1)
set_predicate GhEntryGraph / ghEntryGraph_m (q x) in M using φ :=
  ⟪∀ p, p ∈ x ↔ ∃ t, binary_pred_anchor_l(constₛ(1,q),p,t,q)⟫

noncomputable def ghEntryDecoder (φ : BinarySchema 1) : Formula 1 2 :=
  ghEntryGraph_m φ (.bound 1) .newest

theorem gh_entry_decoder_closed (φ : BinarySchema 1) : (ghEntryDecoder φ).FreeClosed :=
  ghEntryGraph_m_freeClosed φ _ _ rfl rfl

include dl in
theorem gh_entry_absolute (tr : M.TransitiveSet T) (n : Nonempty {a // M.mem a T})
    (q p t : (rt_model_l T n).Domain) :
    Pat.denote (ja_env_l q) p t ↔ Pat.denote (ja_env_l q.val) p.val t.val := by
  rw [BinarySchema.read_open ψ cl,BinarySchema.read_open ψ cl,rt_model_delta_l tr n dl]
  apply Formula.closed_env_l _ cl
  funext i
  exact Fin.cases rfl (fun j => Fin.cases rfl (fun l => Fin.cases rfl (fun a => a.elim0) l) j) i

include Z dl in
set_option maxHeartbeats 1600000 in
theorem gh_entry_native_root (tr : M.TransitiveSet T) (xt : M.mem x T)
    (qt : M.mem q T) (ord : M.IsOrdinal q)
    (cover : GhEntryCover (M:=M) Pat q x T)
    (sound : ∀ p, M.mem p T → ∀ t, M.mem t T → Pat.denote (ja_env_l q) p t → M.mem p x) :
    GhNativeRootDecoder (M:=M) T x (ghEntryDecoder Pat) := by
  let n : Nonempty {a // M.mem a T} := ⟨⟨x,xt⟩⟩
  let N := rt_model_l T n
  let a : N.Domain := ⟨x,xt⟩
  let u : N.Domain := ⟨q,qt⟩
  have oq : Formula.satisfies (ja_env_l u) (KP.ord0_m .newest) := by
    apply (rt_model_delta_l tr n (KP.ord0_delta_l .newest) (ja_env_l u)).mpr
    exact (KP.ord0_sat_l K _ .newest).mpr ord
  refine ⟨xt,(gh_raw_od_model_truth N a _ (gh_entry_decoder_closed Pat)).mpr ⟨u,oq,?_⟩⟩
  intro y
  let ρ : Env N 2 := ⟨Fin.cases y (fun _ => u),fun _ => u⟩
  refine (ghEntryGraph_sat_l Pat ρ (.bound 1) .newest).trans ?_
  have law (p : N.Domain) :
      N.mem p a ↔ ∃ t : N.Domain, Pat.denote (ja_env_l u) p t := by
    constructor
    · intro h
      obtain ⟨t,tt,yes⟩ := cover p.val h
      exact ⟨⟨t,tt⟩,(gh_entry_absolute ψ cl dl tr n u p ⟨t,tt⟩).mpr yes⟩
    rintro ⟨t,h⟩
    exact sound p.val p.property t.val t.property ((gh_entry_absolute ψ cl dl tr n u p t).mp h)
  exact ⟨fun h p => (h p).trans (law p).symm,fun h p => (h p).trans (law p)⟩

#print axioms gh_entry_decoder_closed
#print axioms gh_entry_absolute
#print axioms gh_entry_native_root
end UltimateL.Intro.RankMarker

import UltimateL_WoodinHODMeasuredProjection
import UltimateL_WoodinRankForcingBudget
import UltimateL_SteelRecodedComplement

/-! A local forcing complement certificate in the actual HOD rank cut
of Goldberg--Hathaway Lemma 9.3. The remaining determinacy input is a
highly complete strongly homogeneous presentation at each required
ordinal budget; no claimed universal Baireness of the code is input. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Sealing.Measure
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "H" => hod_model_l Z
local_alias "CZ" => hod_zfc Z
local_alias "W" => ZFC.models_zf_l CZ
local_alias "I" => kp_pair_l (ZF.modelsKP W)

/-- A strong, ambient OD homogeneous presentation of a sign on HOD
reals by a genuine HOD tree. In the application it is the negative
Martin–Solovay tree and its weak-partition-cardinal measures, not the
original positive tree at artificially high completeness. -/
structure HODStrongPresentation (w A κ : H.Domain) where
  p : H.Domain
  indices : H.Domain
  Q : H.Domain
  S : H.Domain
  T : H.Domain
  C : M.Domain
  table : M.Domain
  indexWords : Fseq_space_d I w w indices
  pair : H.IsCartesianProduct I Q w p
  space : Fseq_space_d I w Q S
  tree : Tree_d S T
  defn : Od_d table
  fn : Fn0_d indices.val C table
  completeRows : ∀ s n U, M.mem n w.val → Fn0_d n w.val s → Rd_entry_d s U table →
      ∃ X, Rq_words_d n p.val X ∧ Maximal_d (ℳ := M) X U ∧ Ed_complete_d κ.val X U
  hom : StrongPrefixHomogeneity Z w.val p.val Q.val S.val T.val table
  sign : ∀ x, Fn0_d w w x → (Tp_projection_d I w w Q S T x ↔ H.mem x A)

include Z in
/-- For every forcing in the smaller ZFC rank cut, form the literal
name powersets there, choose a sufficiently complete HOD
presentation, and construct forcing-complementing trees for all reals
of the generic extension. The cofinal-supply input is precisely about
strong homogeneous trees, not complementing trees or a UB test. -/
theorem hod_local_tree_baire_of_strong_presentations (d : RankCut W)
    (C : (d.model W).Models ZFC) {w R A : H.Domain} (wD : H.mem w d.X)
    (real : Baire_d I w R) (count : ∃ f : Nat → H.Domain, Function.Surjective f)
    (present : ∀ τ μ, H.IsOrdinal τ → H.IsOrdinal μ → H.mem τ d.α → H.mem μ d.α →
      ∃ κ, H.IsOrdinal κ ∧ H.mem w κ ∧ H.mem τ κ ∧ H.mem μ κ ∧
        Nonempty (HODStrongPresentation Z w A κ)) :
    LocalTreeBaire W d w R A := by
  intro B U bd _ O
  let w' : (d.model W).Domain := ⟨w,wD⟩
  let B' : (d.model W).Domain := ⟨B,bd⟩
  obtain ⟨S,P₀,P₁,τ,μ,names,p₀,p₁,oτ,oμ,tD,mD,b₀,b₁⟩ :=
    rank_measured_complement_budgets W d C w' B'
  obtain ⟨κ,oκ,wκ,tκ,mκ,⟨data⟩⟩ := present τ.val μ.val oτ oμ tD mD
  obtain ⟨B₀,small,pool,measured⟩ :=
    hod_measured_projection_of_ordinal_definable_homogeneity Z real.1 data.indexWords data.pair data.space
      data.tree data.defn data.fn data.completeRows data.hom
  obtain ⟨L,i,θ,E,J₀,Λ,Y,F,words,index,budget,charts,oΛ,prod,sp,make⟩ :=
    rq_measured_complements_l W CZ real.1 small p₀ b₀ oκ tκ wκ pool
  obtain ⟨T₁,tree₁,nodes₁,proj₁⟩ := make data.Q data.T
  have read x (fx : Fn0_d w w x) : H.mem x A ↔ Td_measured_projection_d w data.p data.Q data.T B₀ x :=
    (data.sign x fx).symm.trans (measured x fx)
  let gc : RQGroundComplement W w R A κ data.p B₀ data.Q data.S data.T := {
    L := L, e := i, θ := θ, C := E, J := J₀, Λ := Λ
    H_tree := Y, R₀ := F, T₁ := T₁
    words := words, index := index, budget := budget, charts := charts
    oΛ := oΛ, pair := prod, space := sp, tree₁ := tree₁, nodes₁ := nodes₁
    proj₀ := data.sign
    proj₁ := fun x fx => (proj₁ x fx).trans (not_congr (read x fx).symm) }
  exact rq_ground_pair_forcing CZ count O real oκ wκ mκ names p₁ b₁ small pool gc
    data.pair data.space data.tree read

#print axioms hod_local_tree_baire_of_strong_presentations
end UltimateL.Intro.RankMarker

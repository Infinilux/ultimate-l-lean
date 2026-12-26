import UltimateL_WoodinGHWoodinBoundedEquality

/-! In a genuine realization of the full-real Vopěnka extension, the
outer extensional equality relation on any bounded square is a set of
that very extension. No comparison table is supplied as a premise. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive Pmax BooleanZF FilterZF
open UltimateL.Sealing WoodinProduct.Hod
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 5400000

theorem gh_woodin_weak_in_realization {w R S I U p f g : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (space : Fseq_space_d J w w S)
    (ul : Maximal_d (ℳ:=M) I U) (cc : Cc_d w I U)
    (fine : ∀ x, M.mem x R → ∃ A, M.mem A U ∧ ∀ i, M.mem i A → M.mem x i)
    (small : ∀ i, M.mem i I → M.CardinalLessOrEqual J i w)
    (ou : Ob_d p U) (idx : Kc_index_d J w f g) {B O z L C : (hb_model_l Z p).Domain}
    (chart : GhWideFibre Z w S p R B.val O.val z.val L.val C.val)
    {x F : M.Domain} (xr : M.mem x R) (filter : GhWideFilter Z w S B.val L.val x F) :
    let H := hb_model_l Z p
    let V := hb_model_zf_l Z p
    let G := fun q : H.Domain => M.mem q.val F
    let E := extension_l H V B O z G
    ∀ (ord : Cond_order_d H B O z) (gen : Generic_d H B O z G)
      (j : FullMap H E) (k : FullMap E M) (Y : E.Domain),
    (∀ a, k.map (j.map a)=a.val) → k.map Y=F →
    (∀ s a, Qval_d H B O z G s a → GhLarsonFibreValue (rowMap Z p) B s F (k.map a)) →
    ∀ A : E.Domain, ∃ Q : E.Domain, Structure.IsSetRelation (kp_pair_l (ZF.modelsKP (preserves_zf_l ord V gen))) Q ∧
      ∀ a b : M.Domain, Rd_entry_d a b (k.map Q) ↔ M.mem a (k.map A) ∧ M.mem b (k.map A) ∧
        GhWideCode Z w S a ∧ GhWideCode Z w S b ∧ ∀ y, M.mem y R → (GhWideCodeRead Z w S a y ↔ GhWideCodeRead Z w S b y) := by
  let H := hb_model_l Z p
  let V := hb_model_zf_l Z p
  let e := rowMap Z p
  let G := fun q : H.Domain => M.mem q.val F
  let E := extension_l H V B O z G
  dsimp only
  intro ord gen j k Y ag kY values A
  let W := preserves_zf_l ord V gen
  obtain ⟨τ,⟨D,td,supp⟩,ta⟩ := value_name_l (M:=H) (B:=B) (R:=O) (z:=z) (U:=G) A
  obtain ⟨T,tab,total⟩ := gh_woodin_name_diff_table Z real ad dc space ul cc fine small ou idx chart supp
  have names := gh_woodin_named_members_on_support Z V e ord gen supp td j k Y A ag kY values ta
  obtain ⟨u,ho⟩ := ZF.exists_omega V
  have uw : u.val=w := (image_omega_kp_l e.map e.inj e.full V K ho).eq_l Z.1 real.1
  let s : H.Domain := ⟨S,gh_wide_fseq_hod Z real.1 space p⟩
  have wo := image_omega_kp_l j.map j.inj j.full V (ZF.modelsKP W) ho
  have onto a (oa : M.IsOrdinal a) : ∃ b, k.map b=a := ⟨j.map (⟨a,ha_ordinal_l Z false p oa⟩ : H.Domain),ag _⟩
  have useTable := @gh_woodin_bounded_equality_relation M E Z W k onto (j.map u) (j.map s) (j.map B) (j.map D) (j.map T) Y R L.val x wo xr
  simp only [ag,kY,uw] at useTable
  exact useTable filter tab (fun a ha b hb => (total a ha b hb).elim fun q h => ⟨q,h.1⟩) A names

#print axioms gh_woodin_weak_in_realization
end UltimateL.Intro.RankMarker

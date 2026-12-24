import UltimateL_WoodinGHWoodinNamedProjection
import UltimateL_WoodinGHWoodinBarePoint
import UltimateL_WoodinGHWoodinWeakRealization
import UltimateL_WoodinGHWoodinWeakRankCut

/-! # Woodin 1.57: the *same* minimal HOD[r][x] is strongly closed

Both readings are interpreted on all reals of the original universe.
The weak clause is literally the ambient equivalence relation cut by
V_α and by this very forcing extension; the strong clause supplies an
internal code for the exterior real projection of each internal code. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive Pmax BooleanZF FilterZF
open UltimateL.Sealing WoodinProduct.Hod
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 5200000

theorem gh_woodin_adjoined_strong {w R S I U p f g : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (space : Fseq_space_d J w w S)
    (ul : Maximal_d (ℳ:=M) I U) (cc : Cc_d w I U)
    (fine : ∀ x, M.mem x R → ∃ A, M.mem A U ∧ ∀ i, M.mem i A → M.mem x i)
    (small : ∀ i, M.mem i I → M.CardinalLessOrEqual J i w)
    (ou : Ob_d p U) (idx : Kc_index_d J w f g) :
    let H := hb_model_l Z p
    let V := hb_model_zf_l Z p
    ∃ B O z L C : H.Domain, GhWideFibre Z w S p R B.val O.val z.val L.val C.val ∧
      ∀ x, M.mem x R → ∃ F, GhWideFilter Z w S B.val L.val x F ∧
        let G := fun q : H.Domain => M.mem q.val F
        let E := extension_l H V B O z G
        Generic_d H B O z G ∧ E.Models ZFC ∧ ∃ (j : FullMap H E) (k : FullMap E M) (X Y : E.Domain),
          (∀ a, k.map (j.map a)=a.val) ∧ k.map X=x ∧ k.map Y=F ∧
          (∀ (P : Structure.{0}) (_ : P.Models ZF) (l : FullMap P M),
            (∀ a : H.Domain, ∃ b, l.map b=a.val) → (∃ b, l.map b=x) →
              ∃ i : FullMap E P, ∀ a, l.map (i.map a)=k.map a) ∧
          (∀ r V₀ : M.Domain, V_d J r V₀ → ∃ P : E.Domain, ∀ t, M.mem t (k.map P) ↔
            M.mem t V₀ ∧ (∃ u : E.Domain, k.map u=t) ∧ GhWideEquivPair Z w R S t) ∧
          ∀ v : E.Domain, ∃ d : E.Domain, GhWideCode Z w S (k.map d) ∧
            ∀ y, M.mem y R → (GhWideCodeRead Z w S (k.map d) y ↔ GhWideProjection Z w R S (k.map v) f g y) := by
  let H := hb_model_l Z p
  let V := hb_model_zf_l Z p
  let e := rowMap Z p
  have hs := gh_wide_fseq_hod Z real.1 space p
  have rp := ob_of_od_l Z p (gh_baire_od Z real)
  obtain ⟨B,O,z,L,C,chart,ba,cf,points⟩ := gh_wide_fibre_exists Z real.1 space hs rp
  have ord := cond_order_l H V.1 (KP.exists_pair (ZF.modelsKP V)) ba.toBoolean_d
  refine ⟨B,O,z,L,C,chart,?_⟩
  intro x xr
  have xf := (real.2 x).mp xr
  obtain ⟨F,filter⟩ := gh_woodin_local_point_filter Z w S B.val L.val x
  let G := fun q : H.Domain => M.mem q.val F
  have eq : (fun q : H.Domain => H.mem q B ∧ GhWideAt Z w S L.val q.val x)=G := funext fun q => propext (filter q.val).symm
  have gen := eq ▸ points x xr
  let E := extension_l H V B O z G
  let W := preserves_zf_l ord V gen
  have sub : M.MemberSubset F (e.map B) := fun u h => ((filter u).mp h).1
  obtain ⟨k,Y,kY,fix,values⟩ := gh_larson_fibre_extension_grounded Z V e ord sub gen
  obtain ⟨b,bg⟩ := gen.inhabited
  obtain ⟨im,ck,full,inj⟩ := check_map_l ord V gen bg
  let j : FullMap H E := ⟨im,inj,full⟩
  have ag a : k.map (j.map a)=a.val := fix a (j.map a) ((gval_check_map_l ord V gen bg im ck a (im a)).mpr rfl)
  have base (a : H.Domain) : ∃ b, k.map b=a.val := ⟨j.map a,ag a⟩
  have recover (P : Structure.{0}) (Z' : P.Models ZF) (l : FullMap P M)
      (ground : ∀ a : H.Domain, ∃ b, l.map b=a.val) :
      (∃ b, l.map b=x) ↔ ∃ b, l.map b=F := by
    have onto a (oa : M.IsOrdinal a) := ground (⟨a,ha_ordinal_l Z false p oa⟩ : H.Domain)
    obtain ⟨v,vo⟩ := ZF.exists_omega Z'
    have ew := (image_omega_kp_l l.map l.inj l.full Z' K vo).eq_l Z.1 real.1
    obtain ⟨A,eA⟩ := ground ⟨S,hs⟩
    obtain ⟨b,eb⟩ := ground B
    obtain ⟨l',el⟩ := ground L
    obtain ⟨c,ec⟩ := ground C
    have read := @gh_woodin_local_point_iff_filter M Z P Z' l onto v A b l' c p R x F vo
    rw [ew,eA,eb,el,ec] at read
    exact read space chart.1 chart.2.1 cf chart.2.2.2.2.2 xr xf filter
  obtain ⟨X,kX⟩ := (recover E W k base).mpr ⟨Y,kY⟩
  refine ⟨F,filter,gen,preserves_zfc_l ord (hb_model_zfc_l Z p) gen,j,k,X,Y,ag,kX,kY,?_,?_,?_⟩
  · intro P Z' l ground hasX
    obtain ⟨i,ok⟩ := gh_larson_full_factor e l ground
    exact gh_larson_factor_realized_extension Z V Z' e l i ok k values ((recover P Z' l ground).mp hasX)
  · have square := gh_woodin_weak_in_realization Z real ad dc space ul cc fine small ou idx chart xr filter
        ord gen j k Y ag kY values
    have cut := gh_woodin_weak_cut_of_relations Z W k square
    have onto a (oa : M.IsOrdinal a) := base (⟨a,ha_ordinal_l Z false p oa⟩ : H.Domain)
    intro r V₀ rank
    exact gh_woodin_weak_rank_cut Z W k onto cut rank
  · intro v
    obtain ⟨τ,nv,vv⟩ := value_name_l (M:=H) (B:=B) (R:=O) (z:=z) (U:=G) v
    have px : Fn0_d w w (k.map X) := by rw [kX]; exact fn0_of_function_l K xf
    have fx : GhWideFilter Z w S B.val L.val (k.map X) F := by rw [kX]; exact filter
    exact gh_woodin_named_projection_in_full Z W k real ad dc space ul cc fine small ou idx base chart nv px fx (values τ v vv)

#print axioms gh_woodin_adjoined_strong
end UltimateL.Intro.RankMarker

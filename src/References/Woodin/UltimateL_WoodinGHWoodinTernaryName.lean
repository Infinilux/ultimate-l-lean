import UltimateL_WoodinGHWoodinReassociate
import UltimateL_WoodinGHWoodinGroundedMark
import UltimateL_WoodinGHWoodinFullNameCode

/-! Woodin 1.57, ternary input. Put the projected coordinate *last*:
the resulting HOD code reads at ((x,y),z) exactly the value under G_x
of the original arbitrary binary-code name, read at (y,z). Thus the
projection theorem can be applied immediately without any informal
identification of bracketings. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive Pmax BooleanZF
open UltimateL.Sealing WoodinProduct.Hod
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 5000000

theorem gh_woodin_reassociate_code {w R S p f g c : M.Domain} (real : Baire_d J w R)
    (space : Fseq_space_d J w w S) (idx : Kc_index_d J w f g) (hc : Hb_d p c)
    {B O z L C : (hb_model_l Z p).Domain}
    (chart : GhWideFibre Z w S p R B.val O.val z.val L.val C.val) :
    ∃ d, Hb_d p d ∧ GhWideCode Z w S d ∧ ∀ t u, Fn0_d w w t → GhReassociate w f g t u →
      (GhWideCodeRead Z w S d t ↔ GhWideCodeRead Z w S c u) := by
  let N := hb_model_l Z p
  let V := hb_model_zf_l Z p
  let e := rowMap Z p
  have hs := gh_wide_fseq_hod Z real.1 space p
  obtain ⟨ba,cf,points⟩ := gh_wide_fibre_sound Z real.1 space hs (ob_of_od_l Z p (gh_baire_od Z real))
    (B:=B) (O:=O) (z:=z) (L:=L) (C:=C) chart
  have ord := cond_order_l N V.1 (KP.exists_pair (ZF.modelsKP V)) ba.toBoolean_d
  obtain ⟨W,wo⟩ := ZF.exists_omega V
  have wEq := (image_omega_kp_l e.map e.inj e.full V K wo).eq_l Z.1 real.1
  let A : N.Domain := ⟨S,hs⟩
  let f₀ : N.Domain := ⟨f,(pair_parameters_hod Z real.1 idx p).1⟩
  let g₀ : N.Domain := ⟨g,(pair_parameters_hod Z real.1 idx p).2⟩
  let c₀ : N.Domain := ⟨c,hc⟩
  let args : Fin 6 → N.Domain := fun i => [W,A,C,f₀,g₀,c₀].get i
  obtain ⟨q,qB,bv⟩ := marked_boolean_value V ba ghReassocFormula gh_reassoc_closed args
  obtain ⟨_,d,_,_,hd,valid,_,law⟩ := gh_wide_label_read Z chart.1 chart.2.1 qB
  refine ⟨d,hd,valid,?_⟩
  intro t u tf rel
  obtain ⟨F,ft⟩ := gh_woodin_local_point_filter Z w S B.val L.val t
  have tr := (real.2 t).mpr (fn0_function_l K tf)
  have eq : (fun u : N.Domain => N.mem u B ∧ GhWideAt Z w S L.val u.val t) =
      (fun u : N.Domain => M.mem (e.map u) F) := funext fun u => propext (ft u.val).symm
  have gen := eq ▸ points t tr
  have sub : M.MemberSubset F (e.map B) := fun u h => ((ft u).mp h).1
  have decide : M.mem (e.map q) F ↔ GhWideCodeRead Z w S d t :=
    (ft q.val).trans ((and_iff_right qB).trans (law t))
  have dec := gh_prefix_decode_points Z real.1 space (fn0_of_function_l K cf) tf (fun s q sq => by
    obtain ⟨_,qb,rs⟩ := (chart.2.2.2.2.2.2 s q).mp sq
    exact (ft q).trans ((and_iff_right qb).trans (rs t tr)))
  let P := fun q : N.Domain => M.mem (e.map q) F
  let E := extension_l N V B O z P
  let V' := preserves_zf_l ord V gen
  obtain ⟨j,k,Y,kY,ag,sem⟩ := gh_grounded_marked_env Z V e ord sub gen
  have onto a (oa : M.IsOrdinal a) : ∃ b, k.map b=a :=
    ⟨j.map (⟨a,ha_ordinal_l Z false p oa⟩ : N.Domain),ag _⟩
  have w' := image_omega_kp_l j.map j.inj j.full V (ZF.modelsKP V') wo
  let ρ : Env E 7 := ⟨Fin.cases Y (fun i => j.map (args i)),fun _ => j.map B⟩
  have base := @gh_reassoc_full_read M E Z V' k onto Y (j.map W) (j.map A) (j.map C)
    (j.map f₀) (j.map g₀) (j.map c₀) w'
  simp only [ag,kY,wEq] at base
  exact decide.symm.trans ((bv _ gen).trans ((sem _ args).trans ((gh_reassoc_reads V' ρ).trans
    (base idx tf rel dec))))

theorem gh_woodin_ternary_name_code {w R S p f g : M.Domain} (real : Baire_d J w R)
    (space : Fseq_space_d J w w S) (idx : Kc_index_d J w f g)
    {B O z L C : (hb_model_l Z p).Domain}
    (chart : GhWideFibre Z w S p R B.val O.val z.val L.val C.val)
    {τ : (hb_model_l Z p).Domain} (name : Name_d (hb_model_l Z p) B τ) :
    ∃ d, Hb_d p d ∧ GhWideCode Z w S d ∧ ∀ x y z h t k,
      Fn0_d w w x → Fn0_d w w y → Fn0_d w w z → GhCodePair w f g x y h →
      GhCodePair w f g h z t → GhCodePair w f g y z k → ∀ G v,
      GhWideFilter Z w S B.val L.val x G → GhLarsonFibreValue (rowMap Z p) B τ G v →
      (GhWideCodeRead Z w S d t ↔ GhWideCodeRead Z w S v k) := by
  obtain ⟨c,hc,_,read⟩ := gh_woodin_full_name_code Z real space idx chart name
  obtain ⟨d,hd,ok,test⟩ := gh_woodin_reassociate_code Z real space idx hc chart
  refine ⟨d,hd,ok,?_⟩
  intro x y z h t k xf yf zf xy hz yz G v point vv
  obtain ⟨u,xk⟩ := gh_codePair_exists Z real.1 idx xf yz.1
  exact (test t u hz.1 ⟨x,y,z,h,k,xf,yf,zf,xy,hz,yz,xk⟩).trans (read x k u xf yz.1 xk G v point vv)

#print axioms gh_woodin_reassociate_code
#print axioms gh_woodin_ternary_name_code
end UltimateL.Intro.RankMarker

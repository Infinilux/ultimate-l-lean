import UltimateL_WoodinGHWoodinTernaryName
import UltimateL_WoodinGHWoodinProjectionLaw
import UltimateL_WoodinGHWoodinWideSectionAbsolute

/-! # Project a binary-code name over HOD[r][x]

Before choosing x, obtain a single ground code for the whole family
(x,y) ↦ ∃z (y,z)∈A_{τ^{G_x}}. Any full ZF intermediate containing the
ground and x then contains the actual section code, correct on *all*
ambient y. No collapse/forcing truth or term-evaluation premise other
than the ordinary actual value of the arbitrary indicated name is used. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive Pmax LargeCardinal FilterZF
open UltimateL.Sealing WoodinProduct.Hod
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 4500000

theorem gh_woodin_named_base_projection {w R S I U p f g : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (space : Fseq_space_d J w w S)
    (ul : Maximal_d (ℳ:=M) I U) (cc : Cc_d w I U)
    (fine : ∀ x, M.mem x R → ∃ A, M.mem A U ∧ ∀ i, M.mem i A → M.mem x i)
    (small : ∀ i, M.mem i I → M.CardinalLessOrEqual J i w)
    (ou : Ob_d p U) (idx : Kc_index_d J w f g)
    {B O z L C : (hb_model_l Z p).Domain}
    (chart : GhWideFibre Z w S p R B.val O.val z.val L.val C.val)
    {τ : (hb_model_l Z p).Domain} (name : Name_d (hb_model_l Z p) B τ) :
    ∃ d, Hb_d p d ∧ GhWideCode Z w S d ∧ ∀ x y h,
      Fn0_d w w x → Fn0_d w w y → GhCodePair w f g x y h → ∀ F v,
      GhWideFilter Z w S B.val L.val x F → GhLarsonFibreValue (rowMap Z p) B τ F v →
      (GhWideCodeRead Z w S d h ↔ GhWideProjection Z w R S v f g y) := by
  obtain ⟨c,hc,ok,read⟩ := gh_woodin_ternary_name_code Z real space idx chart name
  obtain ⟨d,hd,vd,proj⟩ := gh_woodin_projection Z real ad dc space ul cc fine small ou idx hc ok
  refine ⟨d,hd,vd,?_⟩
  intro x y h xf yf xy F v fx vv
  apply (proj h ((real.2 h).mpr (fn0_function_l K xy.1))).trans
  constructor
  · rintro ⟨z,t,zr,_,hz,ct⟩
    have zf := fn0_of_function_l K ((real.2 z).mp zr)
    obtain ⟨k,yz⟩ := gh_codePair_exists Z real.1 idx yf zf
    exact ⟨z,k,zr,(real.2 k).mpr (fn0_function_l K yz.1),yz,
      (read x y z h t k xf yf zf xy hz yz F v fx vv).mp ct⟩
  · rintro ⟨z,k,zr,_,yz,hit⟩
    have zf := fn0_of_function_l K ((real.2 z).mp zr)
    obtain ⟨t,hz⟩ := gh_codePair_exists Z real.1 idx xy.1 zf
    exact ⟨z,t,zr,(real.2 t).mpr (fn0_function_l K hz.1),hz,
      (read x y z h t k xf yf zf xy hz yz F v fx vv).mpr hit⟩

theorem gh_woodin_named_projection_in_full {N : Structure.{0}} (V : N.Models ZF) (e : FullMap N M)
    {w R S I U p f g : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (space : Fseq_space_d J w w S)
    (ul : Maximal_d (ℳ:=M) I U) (cc : Cc_d w I U)
    (fine : ∀ x, M.mem x R → ∃ A, M.mem A U ∧ ∀ i, M.mem i A → M.mem x i)
    (small : ∀ i, M.mem i I → M.CardinalLessOrEqual J i w)
    (ou : Ob_d p U) (idx : Kc_index_d J w f g)
    (ground : ∀ a : (hb_model_l Z p).Domain, ∃ b, e.map b=a.val)
    {B O z L C : (hb_model_l Z p).Domain}
    (chart : GhWideFibre Z w S p R B.val O.val z.val L.val C.val)
    {τ : (hb_model_l Z p).Domain} (name : Name_d (hb_model_l Z p) B τ)
    {x : N.Domain} (xf : Fn0_d w w (e.map x)) {F v : M.Domain}
    (filter : GhWideFilter Z w S B.val L.val (e.map x) F) (value : GhLarsonFibreValue (rowMap Z p) B τ F v) :
    ∃ d : N.Domain, GhWideCode Z w S (e.map d) ∧
      ∀ y, M.mem y R → (GhWideCodeRead Z w S (e.map d) y ↔ GhWideProjection Z w R S v f g y) := by
  obtain ⟨g₀,hg,ok,reads⟩ := gh_woodin_named_base_projection Z real ad dc space ul cc fine small ou idx chart name
  obtain ⟨c,ec⟩ := ground ⟨g₀,hg⟩
  have onto a (oa : M.IsOrdinal a) := ground (⟨a,ha_ordinal_l Z false p oa⟩ : (hb_model_l Z p).Domain)
  obtain ⟨ω,ow⟩ := ZF.exists_omega V
  have ew := image_omega_kp_l e.map e.inj e.full V K ow
  have eqw := ew.eq_l Z.1 real.1
  obtain ⟨A,fs⟩ := ZF.fseq_space_exists_l (kp_pair_l (ZF.modelsKP V)) V ow ω
  have fs' := image_fseq_l V Z e.map e.inj e.full ow ew fs
  rw [eqw] at fs'
  have eqA := Z.1.eq_of_same_members (e.map A) S (fun t => (fs' t).trans (space t).symm)
  obtain ⟨a,b,ind⟩ := kc_index_exists_l V ow
  have im := ind.image_l V Z e.map e.inj e.full ow
  rw [eqw] at im
  obtain ⟨ea,eb⟩ := pair_parameters_unique Z im idx
  have code := (gh_wide_code_absolute Z V e ow ew onto (S:=A) (c:=c)).mpr
    (show GhWideCode Z (e.map ω) (e.map A) (e.map c) by rw [eqw,eqA,ec]; exact ok)
  have fx := (rq_fn_image_l V Z e.map e.inj e.full ω ω x).mpr
    (show Fn0_d (e.map ω) (e.map ω) (e.map x) by rw [eqw]; exact xf)
  obtain ⟨d,dc',rd⟩ := gh_wide_pair_section_full Z V e ow ew fs ind fx code
  have vc := (gh_wide_code_absolute Z V e ow ew onto).mp dc'
  rw [eqw,eqA] at vc
  rw [eqw,eqA,ec,ea,eb] at rd
  refine ⟨d,vc,?_⟩
  intro y yr
  have yf := fn0_of_function_l K ((real.2 y).mp yr)
  obtain ⟨h,xy⟩ := gh_codePair_exists Z real.1 idx xf yf
  exact (rd y h yf xy).trans (reads (e.map x) y h xf yf xy F v filter value)

#print axioms gh_woodin_named_base_projection
#print axioms gh_woodin_named_projection_in_full
end UltimateL.Intro.RankMarker

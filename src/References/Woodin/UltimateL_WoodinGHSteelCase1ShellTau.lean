import UltimateL_WoodinGHSteelFreshTau
import UBScalePositiveFactor

/-! The native tree-production absoluteness test for the actual Case 1
formula. There is no assumed cross-forcing truth transfer. The same
literal checked witness assertion is passed across the lower forcing
and the genuine dense quotient before comparing a newly added real. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary Pmax Relative
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.WeakCollapse UltimateL.Intro
open UltimateL.HODSeat.UBScaleSource
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_option maxHeartbeats 11000000 in
theorem gh_steel_case1_shell_tau
    {P U Q V b κbig w μ ν limHeight m η W P₀ T o f d a₀ x₀ β R A B
      κ₀ Q₀ X₀ T₀ U₀ κ₁ Q₁ X₁ T₁ U₁ κ r : M.Domain}
    (O : Cond_order_d M P U P) (OU : Cond_order_d M Q V Q)
    {F G : M.Domain → Prop} (loGen : Generic_d M P U P F) (hiGen : Generic_d M Q V Q G)
    (hb : M.mem b P) (top : ∀ a, M.mem a P → Entry_d M a b U)
    (count : ∃ e : Nat → M.Domain, Function.Surjective e)
    (hw : M.IsOmega w) (std : Acc M.mem w) (seq : Wd_sequence_d I w η)
    (fn : M.IsSetFunctionFromTo I η w W) (row : Entry_d M o κ η)
    (card : M.IsUncountableCardinal I w κ) (κbigκ : M.mem κbig κ) (μκ : M.mem μ κ)
    (lo : ∀ i δ, Rd_entry_d i δ η → M.mem δ limHeight)
    (limm : M.mem limHeight m) (meas : Measurable_d I m)
    (rankL : ∀ i δ, Rd_entry_d i δ η → ∃ X, V_d I δ X ∧ M.mem P X ∧ M.mem U X)
    (rankH : ∀ i δ, Rd_entry_d i δ η → ∃ X, V_d I δ X ∧ M.mem Q X ∧ M.mem V X)
    (μB : M.mem μ limHeight) (νB : M.mem ν limHeight)
    (sizeL : M.CardinalLessOrEqual I P μ) (sizeH : M.CardinalLessOrEqual I Q ν)
    (sizeAbsorb : M.CardinalLessOrEqual I P κ)
    (φ : HcTwoFormula 0) (ψ : Formula 1 4) (cl : ψ.FreeClosed)
    (fields : GhSteelNativeFields a₀ Q₀ X₀ T₀ Q₁ X₁ T₁ x₀)
    (pairA : GroundPair Z w R A κ₀ Q₀ X₀ T₀ U₀)
    (pairB : GroundPair Z w R B κ₁ Q₁ X₁ T₁ U₁)
    (ord₀ : M.IsOrdinal κ₀) (ord₁ : M.IsOrdinal κ₁)
    (covA : ∀ D S l, M.mem l limHeight → Cond_order_d M D S D → M.CardinalLessOrEqual I D l →
      Cr_force_cover_d (M:=M) D S w Q₀ X₀ T₀ U₀)
    (covB : ∀ D S l, M.mem l limHeight → Cond_order_d M D S D → M.CardinalLessOrEqual I D l →
      Cr_force_cover_d (M:=M) D S w Q₁ X₁ T₁ U₁)
    (accA : Acc M.mem Q₀ ∧ Acc M.mem X₀ ∧ Acc M.mem T₀ ∧ Acc M.mem U₀)
    (accB : Acc M.mem Q₁ ∧ Acc M.mem X₁ ∧ Acc M.mem T₁ ∧ Acc M.mem U₁)
    (zero : ∀ x, ¬ M.mem x o) (idx : Kc_index_d I w f d)
    (xr : Fn0_d w w x₀) (βm : M.mem β m) (βwf : Acc M.mem β)
    (prod : Fp_product_d Z w η P₀ T) (name : Rp_name_d Z w η P₀ r)
    (chosen : GhSteelCheckedTop (n:=2) (ghSteelCase1SymmetricChosen_m (n:=1) φ ψ)
      P₀ T o r (ghSteelCase1LiteralParams w o f d Q₀ X₀ T₀ Q₁ X₁ T₁ β x₀)) :
    let L := extension_l M Z P U P F
    let E := extension_l M Z Q V Q G
    ∀ (k : CheckedMap M L) (e : CheckedMap M E) (l : CheckedMap L E),
      (∀ a, Gval_d M P U P F a (k.map a)) →
      (∀ a, Gval_d M Q V Q G a (e.map a)) →
      (∀ a, l.map (k.map a) = e.map a) →
      NativeShellFactor (preserves_zf_l O Z loGen) (k.map κbig) l →
      ∀ u, Fn0_d (k.map w) (k.map w) u →
      (Formula.satisfies (⟨fun i => [k.map w,k.map a₀,u].get i,fun _ => k.map w⟩ : Env L 3) (ghSteelCase1NativeTau_m φ ψ) ↔
       Formula.satisfies (⟨fun i => [e.map w,e.map a₀,l.map u].get i,fun _ => e.map w⟩ : Env E 3) (ghSteelCase1NativeTau_m φ ψ)) := by
  intro L E k e l kg eg over fac u ur
  let CL := preserves_zfc_l O C loGen
  let CE := preserves_zfc_l OU C hiGen
  let ZL := ZFC.models_zf_l CL
  let ZE := ZFC.models_zf_l CE
  let IL := kp_pair_l (ZF.modelsKP ZL)
  have kω := image_omega_kp_l k.map k.inj k.full Z (ZF.modelsKP ZL) hw
  have eω := image_omega_kp_l e.map e.inj e.full Z (ZF.modelsKP ZE) hw
  have kfn := image_function_l (hEN:=ZL.1) (hPN:=KP.exists_pair (ZF.modelsKP ZL)) k.map k.inj k.full fn
  have efn := image_function_l (hEN:=ZE.1) (hPN:=KP.exists_pair (ZF.modelsKP ZE)) e.map e.inj e.full fn
  have kprod := prod.ground_image_l Z ZL k.map k.inj k.full hw kω fn
  have eprod := prod.ground_image_l Z ZE e.map e.inj e.full hw eω fn
  obtain ⟨s,sn⟩ := rp_name_exists_l ZL kω kfn kprod
  obtain ⟨t,tn⟩ := rp_name_exists_l ZE eω efn eprod
  obtain ⟨q,hq⟩ := loGen.inhabited
  have gb : F b := loGen.upward q b hq hb (top q (loGen.proper q hq).1)
  obtain ⟨p,gp⟩ := hiGen.inhabited
  obtain ⟨jL,jLc,_,_⟩ := check_map_l O Z loGen gb
  obtain ⟨jE,jEc,_,_⟩ := check_map_l OU Z hiGen gp
  have sameL a : jL a = k.map a := (gval_check_map_l O Z loGen gb jL jLc a (k.map a)).mp (kg a)
  have sameE a : jE a = e.map a := (gval_check_map_l OU Z hiGen gp jE jEc a (e.map a)).mp (eg a)
  have kc a s (h : Check_d M b a s) := sameL a ▸ jLc a s h
  have ec a s (h : Check_d M p a s) := sameE a ▸ jEc a s h
  obtain ⟨num,onto⟩ := count
  obtain ⟨numL,ontoL⟩ := extension_countable_l Z (B:=P) (R:=U) (z:=P) (G:=F) num onto
  have zeroL x (hx : L.mem x (k.map o)) : False := by
    obtain ⟨z,hz,_⟩ := (k.full o x).mp hx
    exact zero z hz
  have rowL := (image_entry_iff_l k.map k.inj k.full (KP.exists_pair (ZF.modelsKP Z)) ZL.1 o κ η).mp row
  have cardL : L.IsUncountableCardinal IL (k.map w) (k.map κ) :=
    ⟨small_cardinal_l O C loGen hw card.2 μκ sizeL gb k.map k.inj k.full kc card.1,
      k.mem.mpr card.2⟩
  have sub : L.MemberSubset (k.map κbig) (k.map κ) :=
    (image_subset_iff_l k.map k.inj k.full).mpr (card.1.1.transitive.memberSubset κbigκ)
  obtain ⟨_,incl⟩ := ZF.exists_inclusionInjection ZL IL sub
  obtain ⟨_,inj⟩ := fac.size
  have size' := ZF.exists_compositionInjection ZL IL inj incl
  let enlarged : NativeShellFactor ZL (k.map κ) l := { fac with size := size' }
  have toE : Rp_name_d ZE (l.map (k.map w)) (l.map (k.map η)) (l.map (k.map P₀)) t := by
    rwa [over,over,over]
  let χ := ghSteelCase1SymmetricChosen_m (n:=1) φ ψ
  let χq := ghSteelCase1SymmetricQuery_m (n:=2) φ ψ
  let args := ghSteelCase1LiteralParams w o f d Q₀ X₀ T₀ Q₁ X₁ T₁ β x₀
  let argsL := ghSteelCase1LiteralParams (k.map w) (k.map o) (k.map f) (k.map d)
    (k.map Q₀) (k.map X₀) (k.map T₀) (k.map Q₁) (k.map X₁) (k.map T₁) u (k.map x₀)
  let argsE := ghSteelCase1LiteralParams (e.map w) (e.map o) (e.map f) (e.map d)
    (e.map Q₀) (e.map X₀) (e.map T₀) (e.map Q₁) (e.map X₁) (e.map T₁) (l.map u) (e.map x₀)
  have kcChoice := (gh_steel_checked_top_small C num onto hw fn zero row card sizeAbsorb prod name
    O top loGen gb k.map kg sn χ (gh_steel_case1_symmetric_chosen_closed φ ψ cl) args).mp chosen
  have choicePair := gh_steel_checked_top_shell CL ZE l enlarged numL ontoL kω kfn zeroL rowL cardL
    kprod sn toE χ (gh_steel_case1_symmetric_chosen_closed φ ψ cl) (k.map ∘ args)
  have eChoice : GhSteelCheckedTop χ (e.map P₀) (e.map T) (e.map o) t (e.map ∘ args) := by
    simpa only [over,Function.comp_def] using choicePair.mp kcChoice
  have eq : l.map ∘ argsL = argsE := by
    dsimp only [argsL,argsE]
    rw [gh_steel_case1_literal_params_image]
    simp only [over]
  have qry := gh_steel_checked_top_shell CL ZE l enlarged numL ontoL kω kfn zeroL rowL cardL
    kprod sn toE χq (gh_steel_case1_symmetric_query_closed φ ψ cl) argsL
  rw [eq,over,over,over] at qry
  have fu : Fn0_d (e.map w) (e.map w) (l.map u) := over w ▸
    (rq_fn_image_l ZL ZE l.map l.inj l.full ..).mp ur
  have low := gh_steel_case1_tau_in_fresh_ground C O loGen gb ⟨k.map,k.inj,k.full⟩ kc ⟨num,onto⟩ hw std seq fn
    lo limm meas rankL μB sizeL φ ψ cl fields pairA pairB ord₀ ord₁ covA covB accA accB zero idx xr βm βwf
    prod sn kcChoice u ur
  have high := gh_steel_case1_tau_in_fresh_ground C OU hiGen gp ⟨e.map,e.inj,e.full⟩ ec ⟨num,onto⟩ hw std seq fn
    lo limm meas rankH νB sizeH φ ψ cl fields pairA pairB ord₀ ord₁ covA covB accA accB zero idx xr βm βwf
    prod tn eChoice (l.map u) fu
  exact low.trans (qry.trans high.symm)

#print axioms gh_steel_case1_shell_tau
end UltimateL.Intro.RankMarker

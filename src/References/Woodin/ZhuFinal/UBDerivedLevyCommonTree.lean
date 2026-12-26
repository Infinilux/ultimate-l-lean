import UBDerivedLevyStageCommute
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing YesMetaZFC.SetTheory.Pmax.Prep
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {W:Structure.{0}} (CW:W.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CW
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 7000000

include CW in
/-- For one fixed ordinal tree in a bounded Levy quotient and a real
in another bounded quotient, the full-collapse projection has an
exact witness or exact failure already in one common bounded stage.
No assertion that arbitrary full-collapse reals belong to this union. -/
theorem vp_native_common_tree_projection {ω lam α β X P R Y₀ C S Y₁ D V:W.Domain}
    (hw:W.IsOmega ω) (ol:W.IsOrdinal lam) (αl:W.mem α lam) (βl:W.mem β lam)
    (full:Levy Z ω lam X P R) (small:Levy Z ω α Y₀ C S) (other:Levy Z ω β Y₁ D V)
    {g:W.Domain→Prop} (generic:Generic_d W P R P g)
    (sg:Generic_d W C S C (fun p=>W.mem p C∧g p))
    (og:Generic_d W D V D (fun p=>W.mem p D∧g p))
    (i:FullMap (extension_l W Z C S C (fun p=>W.mem p C∧g p)) (extension_l W Z P R P g))
    (j:FullMap (extension_l W Z D V D (fun p=>W.mem p D∧g p)) (extension_l W Z P R P g))
    (ikeep:∀ τ y,Qval_d W C S C (fun p=>W.mem p C∧g p) τ y→Qval_d W P R P g τ (i.map y))
    (jkeep:∀ τ y,Qval_d W D V D (fun p=>W.mem p D∧g p) τ y→Qval_d W P R P g τ (j.map y))
    {w A Γ F T:(extension_l W Z C S C (fun p=>W.mem p C∧g p)).Domain}
    {y:(extension_l W Z D V D (fun p=>W.mem p D∧g p)).Domain}
    (omega:(extension_l W Z C S C (fun p=>W.mem p C∧g p)).IsOmega w)
    (pair:(extension_l W Z C S C (fun p=>W.mem p C∧g p)).IsCartesianProduct
      (kp_pair_l (ZF.modelsKP (preserves_zf_l (Levy.poset Z small) Z sg))) Γ w A)
    (space:Fseq_space_d (kp_pair_l (ZF.modelsKP (preserves_zf_l (Levy.poset Z small) Z sg))) w Γ F)
    (tree:Tree_d F T)
    (real:Fn0_d (i.map w) (i.map w) (j.map y)) :
    let E := extension_l W Z P R P g
    let ZE := preserves_zf_l (Levy.poset Z full) Z generic
    let JE := kp_pair_l (ZF.modelsKP ZE)
    ∃ γ Y₂ B L,W.mem γ lam∧∃ large:Levy Z ω γ Y₂ B L,
      let H := fun p=>W.mem p B∧g p
      let Z₀ := extension_l W Z B L B H
      ∃ bg:Generic_d W B L B H,∃ s:FullMap Z₀ E,
        ∃ k:FullMap (extension_l W Z C S C (fun p=>W.mem p C∧g p)) Z₀,
          ∃ l:FullMap (extension_l W Z D V D (fun p=>W.mem p D∧g p)) Z₀,
            let ZB := preserves_zf_l (Levy.poset Z large) Z bg
            let JB := kp_pair_l (ZF.modelsKP ZB)
            (∀ a,s.map (k.map a)=i.map a)∧(∀ a,s.map (l.map a)=j.map a)∧
            (Tp_projection_d JE (i.map w) (i.map w) (i.map Γ) (i.map F) (i.map T) (j.map y)↔
             Tp_projection_d JB (k.map w) (k.map w) (k.map Γ) (k.map F) (k.map T) (l.map y)) := by
  -- Keep the existing public parameter for compatibility.
  have _ := og
  intro E ZE JE
  let D₀ := extension_l W Z C S C (fun p=>W.mem p C∧g p)
  let ZD := preserves_zf_l (Levy.poset Z small) Z sg
  obtain ⟨γ,Y₂,B,L,γl,large,bg,s,k,l,kcomm,lcomm⟩ :=
    vp_native_common_stage CW hw ol αl βl full small other generic i j ikeep jkeep
  let ZB := preserves_zf_l (Levy.poset Z large) Z bg
  let CB := preserves_zfc_l (Levy.poset Z large) CW bg
  let JB := kp_pair_l (ZF.modelsKP ZB)
  let KB := ZF.modelsKP ZB
  have wB := image_omega_kp_l k.map k.inj k.full ZD KB omega
  have wE := image_omega_kp_l s.map s.inj s.full ZB (ZF.modelsKP ZE) wB
  have pairB := image_product_l (hEN:=ZB.1) (hPN:=KP.exists_pair KB) k.map k.inj k.full pair
  have spaceB := image_fseq_l ZD ZB k.map k.inj k.full omega wB space
  have treeB := image_tree_l k.map k.inj k.full tree
  have yB : Fn0_d (k.map w) (k.map w) (l.map y) := (rq_fn_image_l ZB ZE s.map s.inj s.full _ _ _).mpr
    ((kcomm w).symm ▸ (lcomm y).symm ▸ real)
  have eq := Iff.intro (tp_projection_reflect_l ZB ZE s.map s.inj s.full wB wE (ZFC.dc_l JB CB wB) pairB spaceB treeB (fn0_function_l KB yB))
    (Tp_projection_d.image_l ZB ZE s.map s.inj s.full pairB)
  simpa only [kcomm,lcomm] using (show ∃ γ Y₂ B L,W.mem γ lam∧∃ large:Levy Z ω γ Y₂ B L,
      let H := fun p=>W.mem p B∧g p
      let Z₀ := extension_l W Z B L B H
      ∃ bg:Generic_d W B L B H,∃ s:FullMap Z₀ E,
        ∃ k:FullMap D₀ Z₀,
          ∃ l:FullMap (extension_l W Z D V D (fun p=>W.mem p D∧g p)) Z₀,
            let ZB := preserves_zf_l (Levy.poset Z large) Z bg
            let JB := kp_pair_l (ZF.modelsKP ZB)
            (∀ a,s.map (k.map a)=i.map a)∧(∀ a,s.map (l.map a)=j.map a)∧
            (Tp_projection_d JE (i.map w) (i.map w) (i.map Γ) (i.map F) (i.map T) (j.map y)↔
             Tp_projection_d JB (k.map w) (k.map w) (k.map Γ) (k.map F) (k.map T) (l.map y)) from
    ⟨γ,Y₂,B,L,γl,large,bg,s,k,l,kcomm,lcomm,by simpa only [kcomm,lcomm] using eq⟩)

#print axioms vp_native_common_tree_projection
end UltimateL.HODSeat.RelativeDegree.Vopenka

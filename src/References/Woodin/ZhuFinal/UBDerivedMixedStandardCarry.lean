import UBDerivedStandardPrefixSubset
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing YesMetaZFC.SetTheory.Pmax.Prep
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
variable {W X:Structure.{0}} (CW:W.Models ZFC) (ZX:X.Models ZF)
local_alias "ZW" => ZFC.models_zf_l CW
local_alias "KW" => ZF.modelsKP ZW
local_alias "J" => kp_pair_l KW
local_alias "KX" => ZF.modelsKP ZX
set_option maxHeartbeats 8000000

include CW ZX in
/-- The mixed L(S,R*) ordinal-code carrying theorem now refers to the
actual standard native Levy presentation, not an unrelated product. -/
theorem vp_mixed_standard_subset_carry (j:FullMap W X)
    {ω A A₀ P R lam T U Q S B L X₀ P' R' G F E H s Dg code:W.Domain}
    {g f:X.Domain}
    (hw:W.IsOmega ω) (af:W.IsSetFunctionFromTo J A ω A₀)
    (big:∀ i κ,Entry_d W i κ A→W.IsUncountableCardinal J ω κ)
    (inc:∀ i j κ δ,W.mem i j→Entry_d W i κ A→Entry_d W j δ A→W.mem κ δ)
    (prod:Fp_product_d ZW ω A P R)
    (comp:VpStandardComparison CW ω A P R lam T U Q S B L X₀ P' R' G F E H)
    (gen:Generic_d W P R P (fun q=>X.mem (j.map q) g))
    (readf:∀ q,X.mem (j.map q) f↔Push_generic_d P' R' H (fun p=>X.mem (j.map p) g) q)
    (rp:Rp_name_d ZW ω A P code)
    (r:FullMap (extension_l W ZW P R P (fun q=>X.mem (j.map q) g)) X)
    (rg:∀ a y,Gval_d W P R P (fun q=>X.mem (j.map q) g) a y→r.map y=j.map a)
    (k:W.Domain→(extension_l W ZW P R P (fun q=>X.mem (j.map q) g)).Domain)
    (kg:∀ a,Gval_d W P R P (fun q=>X.mem (j.map q) g) a (k a))
    {Z₀ T₁ x:(extension_l W ZW P R P (fun q=>X.mem (j.map q) g)).Domain}
    (val:Qval_d W P R P (fun q=>X.mem (j.map q) g) code Z₀)
    (seed:Seed (M:=extension_l W ZW P R P (fun q=>X.mem (j.map q) g)) (k s) Z₀ T₁)
    (ordS:∀ a,W.mem a s→W.IsOrdinal a)
    (nonempty:∃ y,(extension_l W ZW P R P (fun q=>X.mem (j.map q) g)).mem y Z₀)
    (alive:La_d T₁ x)
    (subx:X.MemberSubset (r.map x) (j.map Dg)) :
    VpNativeBoundedValue ZW j ω lam f (r.map x) := by
  let G₀ := fun q=>X.mem (j.map q) g
  have sub : ∀ y,(extension_l W ZW P R P G₀).mem y x→
      (extension_l W ZW P R P G₀).mem y (k Dg) :=
    fun y hy=>r.mem.mp ((rg Dg (k Dg) (kg Dg)).symm ▸ subx _ (r.mem.mpr hy))
  obtain ⟨n,C,V,b,nw,stage,sg,i,ig,τ,y,nt,yv,yi⟩ :=
    vp_mixed_subset_bounded_l ZW rp hw af prod gen k kg val seed ordS nonempty alive sub
  obtain ⟨g₀,g₀sub,readg₀,gr⟩ := vp_prefix_actual_filter ZW ZX j prod stage.stage nw gen
  let h := fun p=>W.mem p C∧G₀ p
  have eq : (fun p=>X.mem (j.map p) g₀)=h := funext fun p=>propext (readg₀ p)
  obtain ⟨e,align⟩ := vp_full_compose ZX i r
  have data : ∃ e':FullMap (extension_l W ZW C V C (fun p=>X.mem (j.map p) g₀)) X,
      (∀ a y,Gval_d W C V C (fun p=>X.mem (j.map p) g₀) a y→e'.map y=j.map a)∧
      ∃ y,e'.map y=r.map x := by
    rw [eq]
    exact ⟨e,fun a y hy=>(align y).trans ((congrArg r.map (ig a y hy)).trans (rg a _ (kg a))),y,(align y).trans (congrArg r.map yi)⟩
  obtain ⟨e',eg',xin⟩ := data
  have sg' : Generic_d W C V C (fun p=>X.mem (j.map p) g₀) := eq.symm ▸ sg
  obtain ⟨V₀,τ',vτ,supp,named⟩ := vp_canonical_subset_support ZW ZX j subx
    (stage.stage.order_l ZW) g₀sub sg' e' eg' xin
  exact vp_standard_prefix_subset_forward CW ZX j hw af big inc prod comp gen readf nw stage.stage
    g₀sub gr subx ⟨V₀,τ',vτ,supp,named⟩

#print axioms vp_mixed_standard_subset_carry
end UltimateL.HODSeat.RelativeDegree.Vopenka

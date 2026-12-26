import UBDerivedMixedSubsetPrefix
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
variable {M:Structure.{0}} (hZF:M.Models ZF)
local_alias "K" => ZF.modelsKP hZF
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 7000000

/-- The actual value already lies in a bounded prefix extension of the
same full generic. The relative model itself need not belong to any
prefix. This holds for arbitrary ground sets D (ordinal codes in
particular), not just real-valued names. -/
theorem vp_mixed_subset_bounded_l {ω A P R W r S D:M.Domain}
    (name:Rp_name_d hZF ω A P r) (hw:M.IsOmega ω)
    (fa:M.IsSetFunctionFromTo I A ω W) (product:Fp_product_d hZF ω A P R)
    {G:M.Domain→Prop} (generic:Generic_d M P R P G)
    (j:M.Domain→(extension_l M hZF P R P G).Domain)
    (ground:∀ a,Gval_d M P R P G a (j a))
    {Z₀ T x:(extension_l M hZF P R P G).Domain}
    (value:Qval_d M P R P G r Z₀)
    (seed:Seed (M:=extension_l M hZF P R P G) (j S) Z₀ T)
    (ordS:∀ a,M.mem a S→M.IsOrdinal a)
    (nonempty:∃ y,(extension_l M hZF P R P G).mem y Z₀)
    (alive:La_d T x)
    (sub:∀ y,(extension_l M hZF P R P G).mem y x→
      (extension_l M hZF P R P G).mem y (j D)) :
    ∃ n C L b,M.mem n ω∧Fp_stage_d hZF ω A n C L b∧
      ∃ _sg:Generic_d M C L C (fun p=>M.mem p C∧G p),
      ∃ e:FullMap (extension_l M hZF C L C (fun p=>M.mem p C∧G p))
        (extension_l M hZF P R P G),
        (∀ a y,Gval_d M C L C (fun p=>M.mem p C∧G p) a y→e.map y=j a)∧
        ∃ τ y,Name_d M C τ∧Qval_d M C L C (fun p=>M.mem p C∧G p) τ y∧e.map y=x := by
  obtain ⟨n,C,L,b,τ,nw,stage,nt,vt⟩ := vp_mixed_subset_prefix_l hZF name hw fa product generic j ground value seed ordS nonempty alive sub
  obtain ⟨sg,e,ei,ef,keep,base⟩ := stage.stage.extension_l hZF product hw nw fa generic
  obtain ⟨y,yv⟩ := name_value_l (R:=L) (z:=C) (U:=fun p=>M.mem p C∧G p) nt
  exact ⟨n,C,L,b,nw,stage,sg,⟨e,ei,ef⟩,
    fun a y g=>(base a y g).unique_l (product.order_l hZF) hZF generic (ground a),
    τ,y,nt,yv,qval_unique_l (keep y τ yv) vt⟩

#print axioms vp_mixed_subset_bounded_l
end UltimateL.HODSeat.RelativeDegree.Vopenka

import ColumnPrunedRegularSource
import ColumnLowPayoffFamilyDescent
import UBStrongCodeSuslin

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal LargeCardinal Pmax FilterZF
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge
open UltimateL.RouteOrdGame UltimateL.Intro.Remark44.Bounded
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
variable {M N:Structure.{0}} (Z:M.Models ZF) (W:N.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "k" => ZF.modelsKP W
local_alias "I" => kp_pair_l k
set_option maxHeartbeats 4000000

include Z W in
/-- No small packet can read the original non-SCS set even in the
surrounding AD model. The actual entire packet descends by the original
real-surjection onto delta and the same-real coding lemma. -/
theorem pruned_no_small_up (e:FullMap N M)
    (allOrd:∀a,M.IsOrdinal a→∃b,N.IsOrdinal b∧e.map b=a)
    {w R θ δ z B:N.Domain} (real:Baire_d I w R) (ad:AD_d I)
    (dc:Dc_d I w) (th:Theta I R θ) (det:∀η,N.mem η θ→OrdinalPullbackDetAt W w η R)
    (ze:∀u,¬N.mem u z) (dθ:N.mem δ θ) (wd:N.mem w δ)
    (ord:N.IsOrdinal δ) (sub:N.MemberSubset B R) (bad:¬GhTwoSuslin W w R B)
    (upper:Baire_d J (e.map w) (e.map R)) (ad':AD_d J)
    (nonmax:∀η Q,N.mem η δ→N.MemberSubset Q η→∃P,(∀a,N.mem a P→N.IsOrdinal a)∧
      ∀x,N.mem x R→¬RelativeIncl (M:=N) R P Q x):
    ∀μ P,M.mem μ (e.map δ)→M.MemberSubset P μ→
      (∀x,M.mem x (e.map R)→(M.mem x (e.map B)↔PrunedCellPay P x))→False := by
  obtain ⟨z₀,_,zw⟩:=real.1.1.1
  obtain ⟨n,nf,no⟩:=Classical.not_not.mp (show ¬¬∃n,N.IsSetFunctionFromTo I n R δ∧N.IsSetSurjectiveOnto I n R δ from
    fun h=>th.2.2 δ dθ ⟨⟨z₀,ord.transitive w wd z₀ zw⟩,h⟩)
  have io:M.IsOrdinal (e.map δ):=(KP.kp_ord_image_l k K e.map e.inj e.full).mp ord
  have fn:=KP.kp_function_from_to_image_l k K e.map e.inj e.full nf
  have onto:=Wadge.move_onto W Z e.inj e.full no
  obtain ⟨id,idi,_⟩:=ZF.exists_identityBijection W I δ
  obtain ⟨Pow,_,pow⟩:=gh_coded_powerset_ad Z k e upper ad' io fn.1.2 onto idi
  intro μ P md ps law
  obtain ⟨ν,nd,rfl⟩:=(e.full δ μ).mp md
  obtain ⟨Q,_,eq⟩:=(e.full Pow P).mp ((pow P).mpr (fun a ap=>io.transitive _ md a (ps a ap)))
  have qs:N.MemberSubset Q ν:=(image_subset_iff_l e.map e.inj e.full).mp (eq.symm ▸ ps)
  obtain ⟨T,to,tn⟩:=nonmax ν Q nd qs
  have imagePay x:PrunedCellPay Q x ↔ PrunedCellPay (e.map Q) (e.map x):=
    (vpPay_image Z W e allOrd prunedCellFormula pruned_cell_formula_closed _).trans
      (Formula.closed_env_l _ (vpPay_closed prunedCellFormula pruned_cell_formula_closed)
        (funext (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0)))))
  exact bad (vp_nonmaximal_code_scs W real ad dc th det ze (fun a aq=>(ord.mem nd).mem (qs a aq)) to
    (fun ⟨c,cr,h⟩=>tn c cr (h c cr (rel_le_refl W z c))) sub prunedCellFormula pruned_cell_formula_closed
    (fun x xr=>e.mem.symm.trans ((law (e.map x) (e.mem.mpr xr)).trans (eq ▸ (imagePay x).symm))))
#print axioms pruned_no_small_up
end UltimateL.RouteCol

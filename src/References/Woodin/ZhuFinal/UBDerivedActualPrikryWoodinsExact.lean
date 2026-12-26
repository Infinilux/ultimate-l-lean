import UBDerivedStemWoodinActual
import UBDerivedActualWoodinSourceExact
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol UltimateL.RouteOrdGame
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong UltimateL.RouteCol.LCFD
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 5500000

include Z in
/-- Actual maximal principal inverse source: the whole local Generation
branch has been paid. One real generic Mathias extension, one literal
HOD, and one increasing native collapse supply of actual Woodins. -/
theorem vp_actual_prikry_woodins_exact
    {w R S o A T₀ : M.Domain}
    (real:Baire_d J w R) (ad:AD_d J) (dc:Dc_d J w)
    (ordS:∀a,M.mem a S→M.IsOrdinal a)
    (inf:LocalInfinityClause Z R) (empty:∀a,¬M.mem a o)
    (max:∀P,(∀q,M.mem q P→M.IsOrdinal q)→
      ∃c,M.mem c R∧∀y,M.mem y R→RelLe o c y→RelativeIncl R P S y)
    (seed:Seed (M:=M) A R T₀) (asub:M.MemberSubset A R) (principal:∀a,La_d T₀ a) :
    ∃ Sinfty T D U F P L b z,
      Seed (M:=M) Sinfty R T∧(∀a,M.mem a Sinfty→M.IsOrdinal a)∧(∀a,La_d T a)∧
      RelDegreeSpace R Sinfty D∧RelMartin R Sinfty D U∧Fseq_space_d J w D F∧
      ∃ O:Cond_order_d M P L P,
        (∀p,M.mem p P↔MathiasCondition Z w F D U p)∧
        (∀p q,Rd_entry_d p q L↔M.mem p P∧M.mem q P∧MathiasOrder p q)∧
        M.mem b P∧(∀a,¬M.mem a z)∧M.mem z F∧(∀q,M.mem q P→Rd_entry_d q b L)∧
        ∃ τ C p₀,Name_d M P τ∧PrikryStemName (M:=M) P b τ∧Ob_d Sinfty τ∧
          MathiasTree Z w F D U z C∧KPair_d M p₀ z C∧
          ∀ (H : M.Domain→Prop),(gen : Generic_d M P L P H)→H p₀→H b→
            let E := extension_l M Z P L P H
            let ZE := preserves_zf_l O Z gen
            ∃ (e : FullMap M E) (g T' : E.Domain),
              (∀ i,E.IsOrdinal i→∃ j,e.map j=i) ∧
              (∀a,Gval_d M P L P H a (e.map a))∧
              Baire_d (kp_pair_l (ZF.modelsKP ZE)) (e.map w) (e.map R)∧
              Qval_d M P L P H τ g∧KPair_d E T' (e.map Sinfty) g∧
              E.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP ZE)) g (e.map w) (e.map D)∧
              (∀p s V,KPair_d M p s V→MathiasTree Z w F D U s V→(H p↔TreeFits (M:=E) (e.map F) g (e.map s) (e.map V)))∧
              (∀ x,M.mem x R→VpCommonHODReal Z ZE e T' w x)∧
              ∃ω B B₀ Q C':(hb_model_l ZE T').Domain,
                VpHODCollapseSupply Z ZE e T' w ω B B₀ Q C'∧
                ∀i δ,Rd_entry_d i δ B→Woodin_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l ZE T'))) δ := by
  obtain ⟨Sinfty,T,sinf,ordInf,allInf,maxInf⟩:=vp_actual_fixed_maximal_principal Z real ad dc ordS inf max seed asub principal
  obtain ⟨D,U,F,P,L,b,z,degs,mu,space,O,pc,order,bp,ze,zf,fo,po,lo,bo,top⟩:=vp_mathias_od_data Z (S:=Sinfty) real
  obtain ⟨G,B,graph⟩:=vp_relative_first_graph Z (S:=Sinfty) (D:=D)
  obtain ⟨lam,hart⟩:=ZF.exists_hartogsNumber Z J w
  obtain ⟨T1,finite⟩:=ZF.fseq_space_exists_l J Z real.1 w
  have loc:=vp_actual_stem_woodin_supply Z real ad dc ordInf inf empty maxInf degs mu space graph hart finite
  have source := vp_prikry_actual_woodin_source_exact Z real ad dc ordInf degs mu space O pc order bp ze zf
    fo po lo bo sinf allInf hart graph loc
  exact ⟨Sinfty,T,D,U,F,P,L,b,z,sinf,ordInf,allInf,degs,mu,space,O,pc,order,bp,ze,zf,top,source⟩

#print axioms vp_actual_prikry_woodins_exact
end UltimateL.HODSeat.RelativeDegree.Vopenka

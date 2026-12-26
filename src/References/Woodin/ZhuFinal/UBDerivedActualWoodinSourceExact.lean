import UBDerivedWoodinSupply
import UBDerivedPrikryWoodinCaptureExact
import UBDerivedWoodinClockOD
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3500000

include Z in
/-- Actual inverse-model Woodin source, with all master, clock,
canonicality, cofinality, collapse and old-real capture components
constructed. Its one outstanding mathematical premise is precisely
the original local Generation result for true finite stems. -/
theorem vp_prikry_actual_woodin_source_exact
    {w R S U D F P L b o T₀ G B lam : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (ord : ∀ i,M.mem i S→M.IsOrdinal i)
    (degrees : RelDegreeSpace R S D) (martin : RelMartin R S D U)
    (space : Fseq_space_d J w D F)
    (order0 : Cond_order_d M P L P)
    (pc : ∀p,M.mem p P↔MathiasCondition Z w F D U p)
    (order : ∀p q,Rd_entry_d p q L↔M.mem p P∧M.mem q P∧MathiasOrder p q)
    (bp : M.mem b P) (oe : ∀x,¬M.mem x o) (of' : M.mem o F)
    (fo : Ob_d S F) (po : Ob_d S P) (lo : Ob_d S L) (bo : Ob_d S b)
    (seed : Seed (M:=M) S R T₀) (all : ∀ a,La_d T₀ a)
    (hart : M.IsHartogsNumber J lam w)
    (graph : VpFirstGraph Z S D B G)
    (loc : VpLocalWoodinSupply Z w S G D F U lam) :
    ∃ τ C p₀,Name_d M P τ∧PrikryStemName (M:=M) P b τ∧Ob_d S τ∧
      MathiasTree Z w F D U o C∧KPair_d M p₀ o C∧
      ∀ (H : M.Domain→Prop),(gen : Generic_d M P L P H)→H p₀→H b→
        let E := extension_l M Z P L P H
        let ZE := preserves_zf_l order0 Z gen
        ∃ (e : FullMap M E) (g T : E.Domain),
          (∀ i,E.IsOrdinal i→∃ j,e.map j=i) ∧
          (∀a,Gval_d M P L P H a (e.map a))∧
          Baire_d (kp_pair_l (ZF.modelsKP ZE)) (e.map w) (e.map R)∧
          Qval_d M P L P H τ g∧ KPair_d E T (e.map S) g ∧
          E.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP ZE)) g (e.map w) (e.map D)∧
          (∀p s V,KPair_d M p s V→MathiasTree Z w F D U s V→(H p↔TreeFits (M:=E) (e.map F) g (e.map s) (e.map V)))∧
          (∀ x,M.mem x R→VpCommonHODReal Z ZE e T w x)∧
          ∃ω A A₀ Q C:(hb_model_l ZE T).Domain,
            VpHODCollapseSupply Z ZE e T w ω A A₀ Q C∧
            ∀i δ,Rd_entry_d i δ A→Woodin_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l ZE T))) δ := by
  have wl : M.mem w lam := (hart.2 w (real.1.isOrdinal K)).mpr
    (by obtain ⟨f,fi,_⟩ := ZF.exists_identityBijection Z J w; exact ⟨f,fi⟩)
  obtain ⟨H,hf,hr⟩ := vp_stem_clock_table Z (S:=S) (G:=G) (F:=F) hart.1 wl
  have ro := baire_is_ob Z (p:=S) real
  have so := ob_parameter_l Z S
  have do' := degree_space_is_ob Z ro so degrees
  have Go := vp_first_graph_od Z graph do'
  have Ho := vp_stem_clock_table_od Z real.1 hart.1 fo Go hf hr
  have counted s a (sa:Rd_entry_d s a H) :
      M.IsOrdinal a∧∃f,M.IsSetFunctionFromTo J f w a∧M.IsSetSurjectiveOnto J f w a := by
    have al := hf.output_mem_of_pairMember sa
    have oa := hart.1.mem al
    have small := (hart.2 a oa).mp al
    have ne : ∃u,M.mem u a := by
      rcases ((hr s a).mp sa).2 with ⟨_,good,_⟩|⟨aw,_⟩
      · obtain ⟨p,t,d,h,_,δ,de,wd⟩ := good
        obtain ⟨v,_,_,inside,_,_,_,_⟩ := wd
        exact ⟨v.val,de ▸ inside⟩
      · obtain ⟨z,_,zw⟩ := real.1.1.1
        exact ⟨z,aw.symm ▸ zw⟩
    exact ⟨oa,vp_injection_nonempty_surj Z small ne⟩
  obtain ⟨τ,C,p₀,nt,law,to,ct,pair₀,master⟩ := vp_prikry_small_generics_woodins_exact Z real ad dc ord
    degrees martin space order0 pc order bp oe of' fo po lo bo seed all hf counted
  refine ⟨τ,C,p₀,nt,law,to,ct,pair₀,?_⟩
  intro H gen pG bg E ZE
  obtain ⟨e,g,T,ords,grd,real',gv,base,gf,fits,cap,preserve⟩ := master H gen pG bg
  refine ⟨e,g,T,ords,grd,real',gv,base,gf,fits,cap,?_⟩
  exact vp_cofinal_stem_woodin_supply Z ZE e real ad hart degrees martin space pc order graph hf hr loc Ho
    seed all ords real' base gf (fun p s V pg ps st=>((fits p s V ps st).mp pg).1) gen bg preserve

#print axioms vp_prikry_actual_woodin_source_exact
end UltimateL.HODSeat.RelativeDegree.Vopenka

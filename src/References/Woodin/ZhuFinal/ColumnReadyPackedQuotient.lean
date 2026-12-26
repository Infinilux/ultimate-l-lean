import ColumnReadyPackedTableBound
import UBRelativeBoundedRankTable
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.HODSeat.RelativeDegree UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 1700000
theorem vp_ready_packed_quotient_bound {w R A₀ S₀ U₀ β ζ S P A B E V L H T idx z o D U F X δ Kmap G : M.Domain}
    (real : Baire_d I w R) (ad : AD_d I)
    (seed : Seed (M:=M) A₀ R S₀)
    (lim : M.IsLimitOrdinal β) (lev : Ja_d S₀ β U₀)
    (su : M.mem S₀ U₀) (ready : GhReadyAt S₀ U₀ su)
    (zβ : M.mem ζ β) (zlim : M.IsLimitOrdinal ζ) (wζ : M.mem w ζ)
    (no : ¬∃N,M.mem N U₀∧M.IsSetFunctionFromTo I N R ζ∧M.IsSetSurjectiveOnto I N R ζ)
    (clock : Turns Z w L H) (words : Fseq_space_d I w w T) (num : Gs_number_d I w T idx)
    (uniform : ∀ y A (seed : Seed (M:=M) S y A),
      let W := la_model_zf_l A Z seed.transitive
      ∃ v l h : (relativeModel Z A).Domain,
        v.val=w ∧ l.val=L ∧ h.val=H ∧ Turns W v l h)
    (rel : ∀x y,M.mem x R→M.mem y R→(Rd_entry_d x y A↔RelLe S x y))
    (space : RelDegreeSpace R S D) (law : RelMartin R S D U) (cc : Cc_d w D U)
    (enum : M.IsSetFunctionFromTo I E G V)
    (gsub : M.MemberSubset G R) (pos : RelPositive R S G)
    (good : ∀y e,Rd_entry_d y e E→RelEnumWitness Z w R S P F y e)
    (ff : M.IsSetFunction I F)
    (secs : RelSectionSet D F B X)
    (ob : M.mem o B) (zw : M.mem z w)
    (zero : ∀d a,Rd_entry_d d a F→M.mem o a)
    (ord : M.IsOrdinal δ) (kf : M.IsSetFunctionFromTo I Kmap X δ)
    (ko : M.IsSetSurjectiveOnto I Kmap X δ)
    (rank : ∀g h i j,Rd_entry_d g i Kmap→Rd_entry_d h j Kmap→(RelLt U g h↔M.mem i j))
    (au : M.mem A U₀) (bu : M.mem B U₀) (eu : M.mem E U₀) (wu : M.mem w U₀)
    (lu : M.mem L U₀) (hu : M.mem H U₀) (tu : M.mem T U₀) (iu : M.mem idx U₀)
    (zu : M.mem z U₀) (vu : M.mem V U₀) : M.mem δ ζ := by
  have tr := ja_transitive_l S₀ (ZF.models_kpi_l Z) seed.transitive lev.2
  obtain ⟨ru,_,_,_,_⟩ := gh_basis_in_actual_ready Z real seed tr su ready
  have range y e (ye : Rd_entry_d y e E) := enum.output_mem_of_pairMember ye
  obtain ⟨G',gu,raw⟩ := vp_ready_packed_table_bound Z seed.transitive lim lev ru au eu wu lu hu tu iu zu vu bu
  have read p x v (pr : M.mem p R) (xr : M.mem x R) (vb : M.mem v B) :
      VpConeRaw G' p x v↔VpPackedRaw Z R A E w L H idx z p x v :=
    (raw p x v pr xr vb).trans (vp_packed_bound_exact Z real clock words num pr xr range)
  have ef y e (ye : Rd_entry_d y e E) : M.IsSetFunction I e := by
    obtain ⟨_,_,_,_,_,hf,_⟩ := good y e ye
    exact hf.1
  have unique p x v t (pr : M.mem p R) (xr : M.mem x R) (vb : M.mem v B) (tb : M.mem t B)
      (vr : VpConeRaw G' p x v) (tr : VpConeRaw G' p x t) : v=t :=
    vp_packed_raw_unique Z real clock num xr enum.1 ef ((read p x v pr xr vb).mp vr) ((read p x t pr xr tb).mp tr)
  have typed p x d v a (pr : M.mem p R) (xr : M.mem x R) (vb : M.mem v B) (dx : RelDegree R S x d)
      (r : VpConeRaw G' p x v) (da : Rd_entry_d d a F) : M.mem v a := by
    obtain ⟨n,nw,c,cr,b,br,la,zn,hc,s,rs,r,rr,fol,lx,y,yr,hy,xy,yx,e,ye,nv⟩ := (read p x v pr xr vb).mp r
    obtain ⟨_,d',a',dy,da',ef,_⟩ := good y e ye
    have dq := (relative_degree_eq Z yr xr dy dx).mpr ⟨(rel y x yr xr).mp yx,(rel x y xr yr).mp xy⟩
    subst d'
    have aq := ff.2 d a' a da' da
    exact aq ▸ ef.output_mem_of_pairMember nv
  have cover g (gx : M.mem g X) : ∃p,M.mem p R∧VpConeRep R S A B G' o p g := by
    have sec := (secs g).mp gx
    have gf := fn0_function_l K sec.1
    obtain ⟨n,c,nw,cr,code⟩ := section_code_exists Z real ad space law cc gsub pos enum good ff gf (fun d v a dv da=>sec.2 d a v da dv) words num clock uniform
    obtain ⟨p,pr,pc⟩ := relative_pack_code Z real clock zw nw cr code
    obtain ⟨c',cr',rp⟩ := vp_packed_raw_section Z real clock words num uniform rel sec pc
    refine ⟨p,pr,vp_raw_cone_rep Z cr' gf.1 rel ?_ (fun x v t xr vb tb=>unique p x v t pr xr vb tb)⟩
    intro x xr above d dx
    obtain ⟨v,vb,dv,rv⟩ := rp x xr ((rel c' x cr' xr).mp above) d dx
    exact ⟨v,vb,(read p x v pr xr vb).mpr rv,dv⟩
  exact vp_ready_cone_quotient_bound Z real seed lim lev su ready zβ zlim wζ no au bu gu ob space law rel secs zero typed unique cover ord kf ko rank

#print axioms vp_ready_packed_quotient_bound
end UltimateL.RouteCol

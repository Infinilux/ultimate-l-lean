import UltimateL_WoodinGHVoteChartedBoundary
import UltimateL_WoodinHCChartLeastStep
import UltimateL_SteelForcingLift
import YesMetaZFC.SetTheory.Ord.SubsetRank

/-! Any individual Suslin representation, even with ordinal alphabet at or
above Theta, admits an ordinary representation with alphabet below Theta.
Only the *used labels* of the canonical leftmost branches are enumerated;
we do not claim the original alphabet is small or obtain any measures. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded Pmax InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ δ Q F T E C : M.Domain}

private set_predicate GhChosenLetter / ghChosenLetter_m (w Q F T x i α) in M using Z, Z.1 :=
  ⟪∃ b, GhChartLeftmost(w,Q,F,T,x,b) ∧ ∃ y a, rd_entry0_sat_l(i,y,b) ∧ kpair0_sat_l(y,a,α)⟫

theorem gh_used_suslin_letters (real : Baire_d J w R) (th : Theta J R θ)
    (ord : M.IsOrdinal δ) (pair : M.IsCartesianProduct J Q w δ)
    (T : M.Domain) :
    ∃ C ρ e, M.MemberSubset C δ ∧ M.mem ρ θ ∧ M.IsSetBijectionFromTo J e C ρ ∧
      ∀ x b i y a j, M.mem x R → GhChartLeftmost Z w Q F T x b →
        Rd_entry_d i y b → J.Codes y a j → M.mem j C := by
  obtainₛ C,read := ⟪j ∈ δ | ∃ x ∈ R, ∃ i ∈ w, GhChosenLetter(w,Q,F,T,x,i,j)⟫
  have sub : M.MemberSubset C δ := fun j h => ((read j).mp h).1
  obtain ⟨ρ,e,o,bij,_⟩ := or_subset_rank_l J Z ord sub
  have small : M.mem ρ θ := by
    apply Classical.byContradiction
    intro notin
    have into : M.MemberSubset θ ρ := by
      rcases KP.ordinal_trichotomy_l K th.1 o with eq | t | r
      · exact eq ▸ fun _ h => h
      · exact o.transitive.memberSubset t
      · exact (notin r).elim
    obtainₛ W,un := ⟪R ∪ θ⟫
    obtainₛ D,_rel,code := ⟪p,k ∈ W | p ∈ R ∧ ∃ x ∈ R, ∃ i ∈ w,
      GhProbeKey(w,x,i,p) ∧ ∃ j, GhChosenLetter(w,Q,F,T,x,i,j) ∧ rd_entry0_sat_l(j,k,e)⟫ using J
    apply gh_no_real_hit Z th (D := D)
    · intro k kt
      obtain ⟨j,jc,jk⟩ := bij.2 k (into k kt)
      obtain ⟨_,x,xr,i,iw,hit⟩ := (read j).mp jc
      obtain ⟨p,pr,key⟩ := gh_probe_key Z real xr iw
      exact ⟨p,pr,(code p k).mpr ⟨(un p).mpr (.inl pr),(un k).mpr (.inr kt),pr,
        x,xr,i,iw,key,j,hit,jk⟩⟩
    · intro p k l pk pl
      obtain ⟨_,_,pr,x,xr,i,_,key,j,⟨b,left,y,a,iy,pair₁⟩,jk⟩ := (code p k).mp pk
      obtain ⟨_,_,_,u,ur,n,_,key',j',⟨b',left',y',a',iy',pair₂⟩,jl⟩ := (code p l).mp pl
      obtain ⟨rfl,rfl⟩ := gh_probe_key_decode Z real xr ur pr key key'
      obtain rfl := gh_chart_leftmost_unique Z real.1 ord pair left left'
      obtain rfl := left.1.1.1.2 _ _ _ iy iy'
      obtain ⟨_,rfl⟩ := kpair_injective_l M pair₁ pair₂
      exact bij.1.1.1.2 _ _ _ jk jl
  refine ⟨C,ρ,e,sub,small,bij,?_⟩
  intro x b i y a j xr left iy aj
  obtain ⟨a',_,j',jd,p⟩ := (pair y).mp (left.1.1.output_mem_of_pairMember iy)
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M p aj
  exact (read j').mpr ⟨jd,x,xr,i,left.1.1.input_mem_of_pairMember iy,b,left,y,a',iy,p⟩

/-- No ordinal-definability or regularity assumption on the starting tree. -/
theorem gh_small_suslin_projection (real : Baire_d J w R) (th : Theta J R θ)
    (ord : M.IsOrdinal δ) (proj : GhOrdinaryProjection Z w δ E) :
    ∃ ρ, M.mem ρ θ ∧ GhOrdinaryProjection Z w ρ E := by
  obtain ⟨Q,F,T,pr,fs,tree,read⟩ := proj
  obtain ⟨C,ρ,e,sub,rt,bij,bounds⟩ := gh_used_suslin_letters Z real th ord pr (F := F) T
  obtainₛ D,pair := ⟪w × C⟫ using J
  obtain ⟨H,hs⟩ := ZF.fseq_space_exists_l J Z real.1 D
  have dq : M.MemberSubset D Q := by
    intro u ud
    obtain ⟨a,aw,j,jc,p⟩ := (pair u).mp ud
    exact (pr u).mpr ⟨a,aw,j,sub j jc,p⟩
  have hF : M.MemberSubset H F := by
    intro s sh
    obtain ⟨n,nw,fn⟩ := (hs s).mp sh
    exact (fs s).mpr ⟨n,nw,fn.mono_target_l J dq⟩
  obtainₛ U,cut := ⟪s ∈ H | s ∈ T⟫
  have tr : Tree_d H U := ⟨fun s su => ((cut s).mp su).1,fun s su r rh rs =>
    (cut r).mpr ⟨rh,tree.2 s ((cut s).mp su).2 r (hF r rh) rs⟩⟩
  have eq (x) (xf : Fn0_d w w x) :
      Tp_projection_d J w w D H U x ↔ Tp_projection_d J w w Q F T x := by
    have xr := (real.2 x).mpr (fn0_function_l K xf)
    constructor
    · rintro ⟨b,bf,path,bx⟩
      refine ⟨b,bf.mono_target_l J dq,?_,bx⟩
      intro s sf sb
      obtain ⟨n,nw,fn⟩ := (fs s).mp sf
      have sd : M.IsSetFunctionFromTo J s n D := by
        refine ⟨fn.1,fn.2.1,fun i iw => ?_⟩
        obtain ⟨a,_,ia⟩ := fn.2.2 i iw
        obtain ⟨p,pp,ps⟩ := ia
        exact ⟨a,bf.output_mem_of_pairMember ⟨p,pp,sb p ps⟩,⟨p,pp,ps⟩⟩
      exact ((cut s).mp (path s ((hs s).mpr ⟨n,nw,sd⟩) sb)).2
    · intro hit
      obtain ⟨b,left⟩ := gh_chart_leftmost_exists Z real.1 ord pr fs hit
      have bd : M.IsSetFunctionFromTo J b w D := by
        refine ⟨left.1.1.1,left.1.1.2.1,fun i iw => ?_⟩
        obtain ⟨y,yq,iy⟩ := left.1.1.2.2 i iw
        obtain ⟨a,aw,j,_,p⟩ := (pr y).mp yq
        exact ⟨y,(pair y).mpr ⟨a,aw,j,bounds x b i y a j xr left iy p,p⟩,iy⟩
      exact ⟨b,bd,fun s sh sb => (cut s).mpr ⟨sh,left.1.2.1 s (hF s sh) sb⟩,left.1.2.2⟩
  obtainₛ D',pr' := ⟪w × ρ⟫ using J
  obtain ⟨H',hs'⟩ := ZF.fseq_space_exists_l J Z real.1 D'
  obtain ⟨_,map⟩ := exists_coord_inj Z pair pr' bij.1
  obtain ⟨U',tr',_,pres⟩ := recode_tree_of_inj Z real.1 map hs hs' tr
  exact ⟨ρ,rt,D',H',U',pr',hs',tr',fun x xf => (pres x).trans ((eq x xf).trans (read x xf))⟩

#print axioms gh_used_suslin_letters
#print axioms gh_small_suslin_projection
end UltimateL.Intro.RankMarker

import UltimateL_WoodinGHInfinitaryBooleanPrune
import UltimateL_WoodinWadgeAD
import UltimateL_WoodinGHRealSplit

/-! Actual continuous pullback in the large-branch half of Woodin's
local infinity-Borel compression argument. Closed total response graphs
alone are not used as if they were continuous selectors. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

private theorem join_initial {w n u u' y y' z z' : M.Domain}
    (hw : M.IsOmega w) (nw : M.mem n w)
    (p : GhSplit Z w u y z) (p' : GhSplit Z w u' y' z')
    (ly : Initial (M:=M) n y y') (lz : Initial (M:=M) n z z') : Initial (M:=M) n u u' := by
  obtain ⟨L,H,c⟩ := gh_clock_exists Z hw
  have cd : GhDigits Z w L H := ⟨c.turns.left.1,c.turns.right.1,c.left_read,c.right_read⟩
  obtain ⟨l,h,g,pl,ph⟩ := p
  obtain ⟨l',h',g',pl',ph'⟩ := p'
  obtain ⟨rfl,rfl⟩ := gh_digits_eq Z hw cd g
  obtain ⟨rfl,rfl⟩ := gh_digits_eq Z hw cd g'
  have atIndex {D a b i j v} (fn : M.IsSetFunctionFromTo I D w w) (split : Re_d I D a b) (ij : Rd_entry_d i j D) :
      Rd_entry_d j v a ↔ Rd_entry_d i v b := by
    constructor
    · exact fun jv => (split.2 _ _).mpr ⟨j,ij,jv⟩
    · intro iv
      obtain ⟨k,ik,kv⟩ := (split.2 i v).mp iv
      exact fn.1.2 _ _ _ ik ij ▸ kv
  intro j jn v jv
  obtain ⟨i,_,ij|ij⟩ := c.turns.cover j ((hw.isOrdinal K).transitive n nw j jn)
  · have low := c.turns.lowL i j ij
    have inn := low.elim (fun eq => eq.symm ▸ jn) ((hw.members_areOrdinals K n nw).transitive j jn i)
    exact (atIndex c.turns.left.1 pl' ij).mpr (ly i inn v ((atIndex c.turns.left.1 pl ij).mp jv))
  · have inn := (hw.members_areOrdinals K n nw).transitive j jn i (c.turns.lowH i j ij)
    exact (atIndex c.turns.right.1 ph' ij).mpr (lz i inn v ((atIndex c.turns.right.1 ph ij).mp jv))

/-- Pull a continuous map back over actual interleaving of two reals;
the resulting ternary graph is topologically closed. -/
private theorem joined_map_closed {w R T h : M.Domain} (real : Baire_d I w R)
    (finite : Fseq_space_d I w w T) (map : Map (M:=M) w R h) :
    ∃ G, Closed (M:=M) R T G ∧ ∀ x, M.mem x R → ∀ y, M.mem y R → ∀ z, M.mem z R →
      (Triple (M:=M) G x y z ↔ ∃ u, M.mem u R ∧ GhSplit Z w u y z ∧ Rd_entry_d u x h) := by
  obtainₛ P,pp := ⟪R × R⟫ using I
  obtainₛ Q,pq := ⟪R × P⟫ using I
  obtainₛ G,cut := ⟪i ∈ Q | ∃ x ∈ R, ∃ y ∈ R, ∃ z ∈ R, ∃ q ∈ P, kpair0_sat_l(q,y,z) ∧
    kpair0_sat_l(i,x,q) ∧ ∃ u ∈ R, GhSplit(w,u,y,z) ∧ rd_entry0_sat_l(u,x,h)⟫
  have graph x (xr : M.mem x R) y (yr : M.mem y R) z (zr : M.mem z R) :
      Triple (M:=M) G x y z ↔ ∃ u, M.mem u R ∧ GhSplit Z w u y z ∧ Rd_entry_d u x h := by
    constructor
    · rintro ⟨q,yz,i,xi,ig⟩
      obtain ⟨_,x',_,y',_,z',_,q',_,yz',xq',h⟩ := (cut i).mp ig
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M xi xq'
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M yz yz'
      exact h
    · intro h
      obtain ⟨q,yz⟩ := I.total y z
      obtain ⟨i,xi⟩ := I.total x q
      have qp := (pp q).mpr ⟨y,yr,z,zr,yz⟩
      exact ⟨q,yz,i,xi,(cut i).mpr ⟨(pq i).mpr ⟨x,xr,q,qp,xi⟩,x,xr,y,yr,z,zr,q,qp,yz,xi,h⟩⟩
  refine ⟨G,?_,graph⟩
  intro x xr y yr z zr miss
  obtain ⟨u,ur,pu⟩ := gh_split_pair Z real yr zr
  obtain ⟨b,br,ub⟩ := map.1.2.1 u ur
  have fx := (real.2 x).mp xr
  have fb := (real.2 b).mp br
  have diff : ∃ i, M.mem i w ∧ ∃ j, Rd_entry_d i j b ∧ ¬ Rd_entry_d i j x := by
    apply Classical.byContradiction
    intro no
    apply miss
    apply (graph x xr y yr z zr).mpr
    have eq : b=x := (fn0_of_function_l K fb).ext_l Z.1 (fn0_of_function_l K fx) (by
      intro i iw
      obtain ⟨j,_,ij⟩ := fb.2.2 i iw
      exact ⟨j,ij,Classical.byContradiction fun bad => no ⟨i,iw,j,ij,bad⟩⟩)
    exact ⟨u,ur,pu,eq ▸ ub⟩
  obtain ⟨i,iw,j,bj,notx⟩ := diff
  obtain ⟨n,nw,decide⟩ := map.2 u ur b br ub i iw
  obtain ⟨m,succ,mw⟩ := real.1.1.2 i iw
  have fy := (real.2 y).mp yr
  have fz := (real.2 z).mp zr
  obtain ⟨s,fs,cs,_⟩ := ds_prefix_l I Z real.1 fx mw
  obtain ⟨t,ft,ct,_⟩ := ds_prefix_l I Z real.1 fy nw
  obtain ⟨v,fv,cv,_⟩ := ds_prefix_l I Z real.1 fz nw
  have sx := (ds_restrict_iff_l I fs fx.1).mp cs
  have ty := (ds_restrict_iff_l I ft fy.1).mp ct
  have vz := (ds_restrict_iff_l I fv fz.1).mp cv
  refine ⟨s,(finite s).mpr ⟨m,mw,fs⟩,t,(finite t).mpr ⟨n,nw,ft⟩,v,(finite v).mpr ⟨n,nw,fv⟩,sx,ty,vz,?_⟩
  intro x' xr' y' yr' z' zr' sx' ty' vz' g
  obtain ⟨u',ur',pu',ux'⟩ := (graph x' xr' y' yr' z' zr').mp g
  have uy : Initial (M:=M) n y y' := fun _ ik => match_prefix (Z:=Z) ft fy ty ty' ik
  have uz : Initial (M:=M) n z z' := fun _ ik => match_prefix (Z:=Z) fv fz vz vz' ik
  have out := decide u' ur' x' xr' ux' (join_initial Z real.1 nw pu pu' uy uz) j bj
  exact notx (match_prefix (Z:=Z) fs ((real.2 x').mp xr') sx' sx succ.predecessor_mem j out)

/-- Native unary code for the strict comparison of f on two reals,
using the same numerical interleaving as the surrounding project. -/
def GhPackedOrdinalRank (w R f P : M.Domain) : Prop :=
  M.MemberSubset P R ∧ ∀ u x y, M.mem u R → M.mem x R → M.mem y R → GhSplit Z w u x y →
    (M.mem u P ↔ Below (M:=M) f x y)

private theorem packed_exists {w R : M.Domain} (real : Baire_d I w R) (f : M.Domain) :
    ∃ P, GhPackedOrdinalRank Z w R f P := by
  obtainₛ P,law := ⟪u ∈ R | ∃ x ∈ R, ∃ y ∈ R, GhSplit(w,u,x,y) ∧ Below(f,x,y)⟫
  refine ⟨P,fun u up => ((law u).mp up).1,?_⟩
  intro u x y ur xr yr split
  constructor
  · intro up
    obtain ⟨_,a,_,b,_,s,lt⟩ := (law u).mp up
    obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 split s
    exact lt
  · intro lt
    exact (law u).mpr ⟨ur,x,xr,y,yr,split,lt⟩

/-- Not only a comparison by a closed relation: an actual Wadge
reduction of a packed prewellorder is covered by the small-size bound. -/
theorem gh_packed_rank_reduction_closed {w R F B P f α : M.Domain}
    (real : Baire_d I w R) (fs : Fseq_space_d I w w F) (ord : M.IsOrdinal α)
    (fn : M.IsSetFunctionFromTo I f R α) (onto : M.IsSetSurjectiveOnto I f R α)
    (pack : GhPackedOrdinalRank Z w R f P) (red : Reduces (M:=M) w R P B) :
    GhClosedRankBelow Z R F B α := by
  obtain ⟨h,map,reduce⟩ := red
  obtain ⟨G,closed,graph⟩ := joined_map_closed Z real fs map
  refine ⟨ord,f,G,fn,onto,closed,?_,?_⟩
  · intro y yr z zr
    obtain ⟨u,ur,split⟩ := gh_split_pair Z real yr zr
    obtain ⟨x,xr,ux⟩ := map.1.2.1 u ur
    exact ⟨x,xr,(graph x xr y yr z zr).mpr ⟨u,ur,split,ux⟩⟩
  · intro x xr y yr z zr g
    obtain ⟨u,ur,split,ux⟩ := (graph x xr y yr z zr).mp g
    exact (reduce u ur x xr ux).symm.trans (pack.2 u y z ur yr zr split)

/-- A genuinely too-wide pruned node yields a concrete continuous
map pulling one real prewellorder back to the ORIGINAL payoff B.
What still needs a proof is a small Boolean code for that prewellorder
from small, uniformly presented child diagrams. -/
theorem gh_large_pruned_continuous_pullback {w R Iw B D μ δ a G h κ T E N F : M.Domain}
    (real : Baire_d I w R) (fs : Fseq_space_d I w w Iw) (ad : AD_d I)
    (br : M.MemberSubset B R) (neg : Cm_d R B D)
    (bound : ∀ α, GhClosedRankBelow Z R Iw D α → M.MemberSubset α μ)
    (ord : M.IsOrdinal κ) (sub : M.MemberSubset T κ) (wf : Wf_rel_d T E)
    (read : ∀ b a, Rd_entry_d b a G ↔ M.mem a T ∧ ∃ x, M.mem x R ∧ GhFirstBooleanChild Z T E N F a b x)
    (od : M.IsOrdinal δ) (large : M.mem μ δ) (ix : M.IsSetInjectionFromTo I h δ T)
    (edges : ∀ i b, Rd_entry_d i b h → Rd_entry_d b a G) :
    ∃ f P, M.IsSetFunctionFromTo I f R δ ∧ M.IsSetSurjectiveOnto I f R δ ∧
      (∀ i b x, Rd_entry_d i b h → M.mem x R → GhFirstBooleanChild Z T E N F a b x → Rd_entry_d x i f) ∧
      GhPackedOrdinalRank Z w R f P ∧ Reduces (M:=M) w R B P := by
  obtain ⟨f,fn,onto,hit⟩ := gh_pruned_child_prewellorder Z ord sub wf read ⟨μ,large⟩ ix edges
  obtain ⟨P,pack⟩ := packed_exists Z real f
  have bad : ¬ Reduces (M:=M) w R P D := by
    intro red
    have small := bound δ (gh_packed_rank_reduction_closed Z real fs od fn onto pack red)
    exact KP.mem_irrefl_d K μ (small μ large)
  exact ⟨f,P,fn,onto,hit,pack,((unary_wadge_semilinearity_of_ad Z real ad) D P B
    (fun x xd => ((neg x).mp xd).1) pack.1 (cm_symm_l br neg)).resolve_left bad⟩

#print axioms gh_packed_rank_reduction_closed
#print axioms gh_large_pruned_continuous_pullback

end UltimateL.Intro.RankMarker

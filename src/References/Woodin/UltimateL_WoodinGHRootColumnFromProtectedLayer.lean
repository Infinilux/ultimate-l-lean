import UltimateL_WoodinGHLocalRootColumn
import UltimateL_WoodinGHPresentedLayerInSource
import UltimateL_WoodinGHPrefixBase

/-! A whole protected native block supplies an actual local root
column in every intermediate weak collapse. It does not manufacture
a presented block containing the least root layer or its real code. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

set_option maxHeartbeats 2200000 in
theorem gh_weak_root_column_of_protected_layer {w R θ f g U V E D Y T : M.Domain}
    (p : GhLayerProtection Z w R θ f g U V E D)
    (tu : M.mem T U) (trT : M.TransitiveSet T) (rt : M.MemberSubset R T)
    (dy : M.MemberSubset D Y) (ye : M.MemberSubset Y E) :
    GhWeakRootColumn (M := M) w R f g Y T := by
  obtain ⟨L,P,F,source,lr,only,read,edge,closed,kept,lit⟩ := p.protectedBlock
  obtain ⟨Q,W,H,wf,qread,keep⟩ :=
    gh_collapse_of_mono_slice Z source read lr closed kept dy ye
  have tv := p.valueIncluded T tu
  obtain ⟨t,tr,tf⟩ := source.onto T tv
  have tl := (only t T tf).mpr tu
  have into a b (ab : Rd_entry_d a b Q) : Rd_entry_d a b P := by
    obtain ⟨ar,br,d,pair,dd⟩ := (qread a b).mp ab
    exact (read a b).mpr ⟨ar,br,d,pair,ye d dd⟩
  have back a b (al : M.mem a L) (bl : M.mem b L)
      (ab : Rd_entry_d a b P) : Rd_entry_d a b Q := by
    obtain ⟨d,pair,dd⟩ := kept a b al bl ab
    exact (qread a b).mpr ⟨lr a al,lr b bl,d,pair,dy d dd⟩
  have col a x (ax : Rd_entry_d a x F) : Rd_entry_d a t Q ↔ M.mem x T := by
    constructor
    · intro at'
      exact (edge a t x T ax tf).mp (into a t at')
    · intro xt
      have xu := by
        -- Membership in T stays in U: all source names of the
        -- predecessors of its protected name already lie in L.
        have at' := (edge a t x T ax tf).mpr xt
        exact (only a x ax).mp (closed a t (source.function.bound_l ax).1 tl at')
      exact back a t ((only a x ax).mpr xu) tl ((edge a t x T ax tf).mpr xt)
  have lower a (at' : Rd_entry_d a t Q) : M.mem a L := by
    exact closed a t ((qread a t).mp at').1 tl (into a t at')
  refine ⟨Q,W,H,t,wf,(keep t T tl).mp tf,qread,?_,?_,?_⟩
  · intro a b bt ab
    obtain ⟨ar,br,_,_,_⟩ := (qread a b).mp ab
    obtain ⟨x,_,ax⟩ := source.function.2.1 a ar
    obtain ⟨y,_,by'⟩ := source.function.2.1 b br
    exact (col a x ax).mpr (trT y ((col b y by').mp bt) x ((edge a b x y ax by').mp (into a b ab)))
  · intro a b d at' bt dt same ad
    obtain ⟨x,_,ax⟩ := source.function.2.1 a (lr a (lower a at'))
    obtain ⟨y,_,by'⟩ := source.function.2.1 b (lr b (lower b bt))
    obtain ⟨z,_,dz⟩ := source.function.2.1 d (lr d (lower d dt))
    have xt := (col a x ax).mp at'
    have yt := (col b y by').mp bt
    have xy : x = y := by
      apply Z.1.eq_of_same_members
      intro v
      constructor
      · intro vx
        obtain ⟨u,_,uv⟩ := source.onto v (source.transitive x (source.function.bound_l ax).2 v vx)
        have ut := (col u v uv).mpr (trT x xt v vx)
        have ua := back u a (lower u ut) (lower a at') ((edge u a v x uv ax).mpr vx)
        exact (edge u b v y uv by').mp (into u b ((same u ut).mp ua))
      · intro vy
        obtain ⟨u,_,uv⟩ := source.onto v (source.transitive y (source.function.bound_l by').2 v vy)
        have ut := (col u v uv).mpr (trT y yt v vy)
        have ub := back u b (lower u ut) (lower b bt) ((edge u b v y uv by').mpr vy)
        exact (edge u a v x uv ax).mp (into u a ((same u ut).mpr ub))
    have xz := (edge a d x z ax dz).mp (into a d ad)
    exact back b d (lower b bt) (lower d dt) ((edge b d y z by' dz).mpr (xy ▸ xz))
  · intro x a xr pair
    have ax := lit x a xr pair
    have at' := (col a x ax).mpr (rt x xr)
    exact ⟨(keep a x (lower a at')).mp ax,at'⟩

theorem gh_martin_decoder_of_protected_layer {w R θ f g A S x U V E D T κ W : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (idx : Kc_index_d J w f g) (xr : M.mem x R)
    (ok : M.IsOrdinal κ)
    (small : ∀ i, M.mem i κ → GhUnionClosed Z w R θ i)
    (bad : ¬ GhUnionClosed Z w R θ κ)
    (parts : ∀ i, M.mem i κ → ∀ B, GhIndexCell (M := M) R W i B → GhPresented Z w R θ B)
    (union : GhIndexUnion (M := M) R W κ E)
    (prot : GhLayerProtection Z w R θ f g U V E D)
    (tu : M.mem T U)
    (ar : M.MemberSubset A R) (seed : Seed (M := M) A R S)
    (trT : M.TransitiveSet T) (st : M.mem S T) (ready : GhReadyAt (M := M) S T st)
    (root : GhNativeRootDecoder (M := M) T x decode) :
    GhDecoderWitness Z w R θ (fun i => [x,f,g].get i) := by
  have rt : M.MemberSubset R T := by
    obtain ⟨p,pr,tc⟩ := seed
    exact trT R (trT S st R (tc.1 p tc.2.1 R ((pr R).mpr (.inr rfl))))
  obtain ⟨_,D',H,X,I,u',_,_,chart,vote,_,_,Y₀,yI,all⟩ :=
    gh_martin_vote_with_base Z real ad dc th ok small bad parts union prot.presented prot.included
  have column : GhSliceLarge (M := M) I R H u' (fun Y => GhWeakRootColumn (M := M) w R f g Y T) :=
    ⟨Y₀,yI,fun d Y dy sl => gh_weak_root_column_of_protected_layer Z prot tu trT rt
      (all d dy Y sl).1 (all d dy Y sl).2⟩
  exact gh_decoder_of_weak_root_column_vote Z real ad dc th idx xr chart vote ar seed trT st ready root column

#print axioms gh_weak_root_column_of_protected_layer
#print axioms gh_martin_decoder_of_protected_layer
end UltimateL.Intro.RankMarker

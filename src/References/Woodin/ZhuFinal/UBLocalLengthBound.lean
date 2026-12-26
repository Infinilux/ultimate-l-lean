import UBBooleanLocalInfinity
import UltimateL_WoodinGHWadgeTable
import UltimateL_WoodinGHCodedPowerset
import UltimateL_WoodinGHCodedTransfer
import UltimateL_WoodinGHReflectingRanks
import UltimateL_WoodinGHNativeNormRanks
import UltimateL_Intro_PreorderTransfer
import UltimateL_WoodinGHRealSplit

/-! The local bound in Woodin's infinity-Borel compression argument
(Larson, *An Introduction to AD+*, §6.2, Theorem 6.7). The supremum
of the lengths reducible to a fixed payoff or its complement must be
*strictly* below the small model's Theta, not merely a collection
of lengths which are individually below Theta. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Intro.Wadge
variable {M N : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

private set_predicate GhPresentedRank / ghPresentedRank_m (w T U V E d R B c x i) in M using Z, Z.1, I :=
  ⟪∃ α f, Formula.satisfies_isOrdinal_iff(α) ∧ fn0_sat_l(R,α,f) ∧
    (∀ v ∈ α, ∃ y ∈ R, rd_entry0_sat_l(y,v,f)) ∧
    (∀ y ∈ R, ∀ z ∈ R, Pull(w,T,U,V,E,d,R,B,c,y,z) ↔ Below(f,y,z)) ∧ rd_entry0_sat_l(x,i,f)⟫

include Z in
private theorem presented_rank_unique (b : Basis M) {R B c x i j}
    (xr : M.mem x R)
    (hi : GhPresentedRank (M:=M) b.w b.T b.U b.V b.E b.d R B c x i)
    (hj : GhPresentedRank (M:=M) b.w b.T b.U b.V b.E b.d R B c x j) : i=j := by
  obtain ⟨_,f,oa,ff,fs,fl,xi⟩ := hi
  obtain ⟨_,g,ob,gf,gs,gl,xj⟩ := hj
  exact Wadge.determined Z oa ob (fn0_function_l K ff) (fn0_function_l K gf) fs gs
    (fun u ur v vr => (fl u ur v vr).symm.trans (gl u ur v vr)) x xr i j xi xj

private set_predicate GhPresentedPoint / ghPresentedPoint_m (w T U V E d R B r i) in M using Z, Z.1, I :=
  ⟪∃ c ∈ R, ∃ x ∈ R, GhSplit(w,r,c,x) ∧ GhPresentedRank(w,T,U,V,E,d,R,B,c,x,i)⟫

/-- One bound for ALL the closed-graph real codes for reductions to B.
No determinacy, regularity of Theta, or uniform choice of rank graphs. -/
theorem gh_uniform_preorder_bound_zhu (b : Basis M) {R B θ} (real : Baire_d I b.w R) (th : Theta I R θ) :
    ∃ δ, M.mem δ θ ∧ ∀ c α, M.mem c R → Presents b R B c α → M.MemberSubset α δ := by
  classical
  obtain ⟨z,zt⟩ := th.2.1.1
  let w := b.w
  let T := b.T
  let U := b.U
  let V := b.V
  let E := b.E
  let d := b.d
  have unique {r i j} (hi : GhPresentedPoint Z w T U V E d R B r i)
      (hj : GhPresentedPoint Z w T U V E d R B r j) : i=j := by
    obtain ⟨c,_,x,xr,p,h⟩ := hi
    obtain ⟨c',_,x',_,p',g⟩ := hj
    obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 p p'
    exact presented_rank_unique Z b xr h g
  obtainₛ (point) F,fn,law := ⟪r ∈ R ↦ i ∈ θ | (i ∈ θ ∧ GhPresentedPoint(w,T,U,V,E,d,R,B,r,i)) ∨
    (i = z ∧ ¬(∃ j ∈ θ, GhPresentedPoint(w,T,U,V,E,d,R,B,r,j)))⟫ using I
  case value =>
    intro r _
    by_cases yes : ∃ i, M.mem i θ ∧ GhPresentedPoint Z w T U V E d R B r i
    · obtain ⟨i,it,pi⟩ := yes
      exact ⟨i,it,.inl ⟨it,pi⟩,fun j h => h.elim (fun a => unique pi a.2)
        (fun a => (a.2 ⟨i,it,pi⟩).elim)⟩
    · exact ⟨z,zt,.inr ⟨rfl,yes⟩,fun j h => h.elim (fun a => (yes ⟨j,a⟩).elim)
        (fun a => a.1.symm)⟩
  have no : ¬ M.IsSetSurjectiveOnto I F R θ := fun onto => th.2.1.2 ⟨F,fn,onto⟩
  obtain ⟨δ,dt,missing⟩ : ∃ δ, M.mem δ θ ∧ ¬ ∃ r, M.mem r R ∧ Rd_entry_d r δ F := by
    exact Classical.byContradiction fun neg => no (fun i it => Classical.byContradiction
      (fun bad => neg ⟨i,it,bad⟩))
  refine ⟨δ,dt,?_⟩
  intro c α cr hα i ia
  obtain ⟨oa,f,ff,onto,fl⟩ := hα
  have notin : ¬ M.mem δ α := by
    intro da
    obtain ⟨x,xr,xd⟩ := onto δ da
    obtain ⟨r,rr,p⟩ := gh_split_pair Z real cr xr
    exact missing ⟨r,rr,(law r δ).mpr ⟨rr,.inl ⟨dt,c,cr,x,xr,p,α,f,oa,ff,onto,fl,xd⟩⟩⟩
  rcases KP.ordinal_trichotomy_l K oa (th.1.mem dt) with rfl|ad|da
  · exact ia
  · exact (th.1.mem dt).transitive α ad i ia
  · exact (notin da).elim

#print axioms gh_uniform_preorder_bound_zhu
/-- A genuine reduction of the strict comparison of an ordinal norm
to the indicated payoff. The response graph may be multivalued, so
continuous Wadge reductions are included. -/
def GhClosedRankBelow_zhu (Z : M.Models ZF) (R F B α : M.Domain) : Prop :=
  M.IsOrdinal α ∧ ∃ f H, M.IsSetFunctionFromTo I f R α ∧ M.IsSetSurjectiveOnto I f R α ∧
  Wadge.Closed (M:=M) R F H ∧
  (∀ y, M.mem y R → ∀ z, M.mem z R → ∃ x, M.mem x R ∧ Triple (M:=M) H x y z) ∧
  ∀ x, M.mem x R → ∀ y, M.mem y R → ∀ z, M.mem z R → Triple (M:=M) H x y z →
    (M.mem x B ↔ Below (M:=M) f y z)

private theorem rank_pulls_back (W : N.Models ZF) (e : FullMap N M) {r B : N.Domain}
    (inner : Im_d e.map) (b : Basis N) (valid : b.Valid W r) {w F α : M.Domain}
    (real : Baire_d I w (e.map r)) (fs : Fseq_space_d I w w F)
    (h : GhClosedRankBelow_zhu Z (e.map r) F (e.map B) α) :
    ∃ c β, N.mem c r ∧ Presents b r B c β ∧ e.map β=α := by
  let k := ZF.modelsKP W
  let J := kp_pair_l k
  obtain ⟨oa,f,H,fn,onto,closed,total,win⟩ := h
  obtain ⟨Q,q⟩ := Wadge.below_set Z (e.map r) f
  obtain ⟨c,cr,read⟩ := Wadge.forward_code Z W inner valid real fs closed total
    (fun x hx y hy z hz h => (win x hx y hy z hz h).trans (q y hy z hz).symm)
  let w0 := b.w
  let T0 := b.T
  let U0 := b.U
  let V0 := b.V
  let E0 := b.E
  let d0 := b.d
  obtainₛ P,prod := ⟪r × r⟫ using J
  obtainₛ A,cut := ⟪p ∈ P | ∃ x ∈ r, ∃ y ∈ r, kpair0_sat_l(p,x,y) ∧ Pull(w0,T0,U0,V0,E0,d0,r,B,c,x,y)⟫
  have edge u (ur : N.mem u r) v (vr : N.mem v r) :
      Rd_entry_d u v A ↔ Rep b r B c u v := by
    constructor
    · rintro ⟨p,puv,pa⟩
      obtain ⟨_,x,_,y,_,pxy,ok⟩ := (cut p).mp pa
      obtain ⟨rfl,rfl⟩ := kpair_injective_l N puv pxy
      exact ok
    · intro yes
      obtain ⟨p,uv⟩ := J.total u v
      exact ⟨p,uv,(cut p).mpr ⟨(prod p).mpr ⟨u,ur,v,vr,uv⟩,u,ur,v,vr,uv,yes⟩⟩
  have compare : GhRowNormComparison e r A f (fun _ => ()) := by
    intro u v i j ur vr ui vj
    exact (edge u ur v vr).trans ((read u ur v vr).trans ((q _ (e.mem.mpr ur) _ (e.mem.mpr vr)).trans
      ((Wadge.below_iff Z fn ui vj).trans ⟨fun h => ⟨rfl,h⟩,And.right⟩)))
  obtain ⟨β,g,ob,gn,gs,rank⟩ := gh_native_norm_ranks W Z e oa fn compare
  have gc := KP.kp_function_from_to_image_l k K e.map e.inj e.full gn
  have so := Wadge.move_onto W Z e.inj e.full gs
  have bo := (KP.kp_ord_image_l k K e.map e.inj e.full).mp ob
  have innerRank u (ur : N.mem u r) v (vr : N.mem v r) :
      Below (M:=M) f (e.map u) (e.map v) ↔ Below (M:=N) g u v := by
    obtain ⟨a,_,ua⟩ := fn.2.2 _ (e.mem.mpr ur)
    obtain ⟨d,_,vd⟩ := fn.2.2 _ (e.mem.mpr vr)
    obtain ⟨i,_,ui⟩ := gn.2.2 _ ur
    obtain ⟨j,_,vj⟩ := gn.2.2 _ vr
    exact (Wadge.below_iff Z fn ua vd).trans ((rank u v a d i j rfl ua vd ui vj).2.trans
      (Wadge.below_iff W gn ui vj).symm)
  have agree x (xr : M.mem x (e.map r)) y (yr : M.mem y (e.map r)) :
      Below (M:=M) (e.map g) x y ↔ Below (M:=M) f x y := by
    obtain ⟨u,ur,rfl⟩ := (e.full r x).mp xr
    obtain ⟨v,vr,rfl⟩ := (e.full r y).mp yr
    exact (Wadge.move_below W Z e.inj e.full gn ur vr).symm.trans (innerRank u ur v vr).symm
  have eq := Wadge.determined Z bo oa gc fn so onto agree
  refine ⟨c,β,cr,⟨ob,g,fn0_of_function_l k gn,gs,fun u ur v vr =>
    (read u ur v vr).trans ((q _ (e.mem.mpr ur) _ (e.mem.mpr vr)).trans (innerRank u ur v vr))⟩,?_⟩
  apply Z.1.eq_of_same_members
  intro i
  constructor
  · intro ib
    obtain ⟨x,xr,xi⟩ := so i ib
    obtain ⟨j,ja,xj⟩ := fn.2.2 x xr
    exact (eq x xr i j xi xj).symm ▸ ja
  · intro ia
    obtain ⟨x,xr,xi⟩ := onto i ia
    obtain ⟨j,jb,xj⟩ := gc.2.2 x xr
    exact (eq x xr j i xj xi) ▸ jb

/-- In a common-real inner model with its true Theta, there is *one*
δ < Θ bounding the lengths of all ambient prewellorders whose strict
relations reduce (by closed response graphs) to B or its complement.
Thus the bound is in the smaller model, not just in the AD overmodel.
This is the local-size ingredient of Larson 6.7, not code compression. -/
theorem gh_local_delta_bound_zhu (W : N.Models ZF) (e : FullMap N M) (inner : Im_d e.map)
    {r B D θ v : N.Domain} {w F : M.Domain} (nr : Baire_d (kp_pair_l (ZF.modelsKP W)) v r)
    (th : Theta (kp_pair_l (ZF.modelsKP W)) r θ) (real : Baire_d I w (e.map r))
    (fs : Fseq_space_d I w w F) :
    ∃ δ : N.Domain, N.mem δ θ ∧ ∀ α,
      GhClosedRankBelow_zhu Z (e.map r) F (e.map B) α ∨ GhClosedRankBelow_zhu Z (e.map r) F (e.map D) α →
      M.MemberSubset α (e.map δ) := by
  obtain ⟨b,valid⟩ := Wadge.basis_exists W nr
  obtain ⟨p,pt,b1⟩ := gh_uniform_preorder_bound_zhu W b (B:=B) valid.reals th
  obtain ⟨q,qt,b2⟩ := gh_uniform_preorder_bound_zhu W b (B:=D) valid.reals th
  have one (E κ : N.Domain) (bound : ∀ c a, N.mem c r → Presents b r E c a → N.MemberSubset a κ)
      (α : M.Domain) (red : GhClosedRankBelow_zhu Z (e.map r) F (e.map E) α) :
      M.MemberSubset α (e.map κ) := by
    obtain ⟨c,a,cr,pres,rfl⟩ := rank_pulls_back Z W e inner b valid real fs red
    exact (image_subset_iff_l e.map e.inj e.full).mpr (bound c a cr pres)
  have choose (δ : N.Domain) (dt : N.mem δ θ) (pδ : N.MemberSubset p δ) (qδ : N.MemberSubset q δ) :
      ∃ δ : N.Domain, N.mem δ θ ∧ ∀ α,
        GhClosedRankBelow_zhu Z (e.map r) F (e.map B) α ∨ GhClosedRankBelow_zhu Z (e.map r) F (e.map D) α →
        M.MemberSubset α (e.map δ) := by
    refine ⟨δ,dt,fun α red i ia => ?_⟩
    rcases red with h|h
    · exact ((image_subset_iff_l e.map e.inj e.full).mpr pδ) i (one B p b1 α h i ia)
    · exact ((image_subset_iff_l e.map e.inj e.full).mpr qδ) i (one D q b2 α h i ia)
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP W) (th.1.mem pt) (th.1.mem qt) with rfl|pq|qp
  · exact choose p pt (fun _ => id) (fun _ => id)
  · exact choose q qt ((th.1.mem qt).transitive.memberSubset pq) (fun _ => id)
  · exact choose p pt (fun _ => id) ((th.1.mem pt).transitive.memberSubset qp)

#print axioms gh_local_delta_bound_zhu

include Z in
private theorem transpose_closed {R T H : M.Domain} (closed : Wadge.Closed (M:=M) R T H) :
    ∃ G, Wadge.Closed (M:=M) R T G ∧ ∀ x, M.mem x R → ∀ y, M.mem y R → ∀ z, M.mem z R →
      (Triple (M:=M) G x y z ↔ Triple (M:=M) H x z y) := by
  obtainₛ P,pp := ⟪R × R⟫ using I
  obtainₛ Q,pq := ⟪R × P⟫ using I
  obtainₛ G,cut := ⟪i ∈ Q | ∃ x ∈ R, ∃ y ∈ R, ∃ z ∈ R, ∃ q ∈ P, kpair0_sat_l(q,y,z) ∧
    kpair0_sat_l(i,x,q) ∧ Triple(H,x,z,y)⟫
  have law x (xr : M.mem x R) y (yr : M.mem y R) z (zr : M.mem z R) :
      Triple (M:=M) G x y z ↔ Triple (M:=M) H x z y := by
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
  refine ⟨G,?_,law⟩
  intro x xr y yr z zr neg
  obtain ⟨s,st,t,tt,u,ut,sx,tz,uy,box⟩ := closed x xr z zr y yr (fun a => neg ((law x xr y yr z zr).mpr a))
  exact ⟨s,st,u,ut,t,tt,sx,uy,tz,fun a ar b br c cr sa ub tc h =>
    box a ar c cr b br sa tc ub ((law a ar b br c cr).mp h)⟩

/-- The usual non-strict prewellorder: f(y) ≤ f(z) is the negation of
the reversed strict comparison. -/
def GhClosedPrewellBelow_zhu (Z : M.Models ZF) (R F B α : M.Domain) : Prop :=
  M.IsOrdinal α ∧ ∃ f H, M.IsSetFunctionFromTo I f R α ∧ M.IsSetSurjectiveOnto I f R α ∧
  Wadge.Closed (M:=M) R F H ∧
  (∀ y, M.mem y R → ∀ z, M.mem z R → ∃ x, M.mem x R ∧ Triple (M:=M) H x y z) ∧
  ∀ x, M.mem x R → ∀ y, M.mem y R → ∀ z, M.mem z R → Triple (M:=M) H x y z →
    (M.mem x B ↔ ¬ Below (M:=M) f z y)

private theorem strict_of_weak {R F B D α : M.Domain} (dual : ∀ x, M.mem x R → (M.mem x D ↔ ¬M.mem x B))
    (weak : GhClosedPrewellBelow_zhu Z R F B α) : GhClosedRankBelow_zhu Z R F D α := by
  classical
  obtain ⟨ord,f,H,fn,onto,closed,total,win⟩ := weak
  obtain ⟨G,cg,flip⟩ := transpose_closed Z closed
  refine ⟨ord,f,G,fn,onto,cg,?_,?_⟩
  · intro y yr z zr
    obtain ⟨x,xr,h⟩ := total z zr y yr
    exact ⟨x,xr,(flip x xr y yr z zr).mpr h⟩
  · intro x xr y yr z zr h
    exact (dual x xr).trans ((not_congr (win x xr z zr y yr ((flip x xr y yr z zr).mp h))).trans Classical.not_not)

theorem gh_local_prewellorder_bound_zhu (W : N.Models ZF) (e : FullMap N M) (inner : Im_d e.map)
    {r B D θ v : N.Domain} {w F : M.Domain} (nr : Baire_d (kp_pair_l (ZF.modelsKP W)) v r)
    (th : Theta (kp_pair_l (ZF.modelsKP W)) r θ) (real : Baire_d I w (e.map r))
    (fs : Fseq_space_d I w w F) (compl : ∀ x, N.mem x r → (N.mem x D ↔ ¬N.mem x B)) :
    ∃ δ : N.Domain, N.mem δ θ ∧ ∀ α,
      GhClosedPrewellBelow_zhu Z (e.map r) F (e.map B) α ∨ GhClosedPrewellBelow_zhu Z (e.map r) F (e.map D) α →
      M.MemberSubset α (e.map δ) := by
  classical
  have dual x (xr : M.mem x (e.map r)) : M.mem x (e.map D) ↔ ¬M.mem x (e.map B) := by
    obtain ⟨u,ur,rfl⟩ := (e.full r x).mp xr
    exact e.mem.trans ((compl u ur).trans (not_congr e.mem).symm)
  obtain ⟨δ,dt,bound⟩ := gh_local_delta_bound_zhu Z W e inner nr th real fs (B:=B) (D:=D)
  refine ⟨δ,dt,fun α h => bound α ?_⟩
  rcases h with pos|neg
  · exact .inr (strict_of_weak Z dual pos)
  · exact .inl (strict_of_weak Z (fun x xr => ((not_congr (dual x xr)).trans Classical.not_not).symm) neg)

#print axioms gh_local_prewellorder_bound_zhu

/-- For the two signs of B, there is a common bound whose ENTIRE ambient
powerset is in the smaller model. This pulls back every compressed
ordinal-subset code at that bound, without a pointclass closure postulate.
The separate syntactic compression of a given infinity-Borel definition
is not one of the hypotheses and is not concluded by this theorem. -/
theorem gh_local_prewellorder_code_carrier_zhu (W : N.Models ZF) (e : FullMap N M) (inner : Im_d e.map)
    {r B D θ v : N.Domain} {F : M.Domain} (nr : Baire_d (kp_pair_l (ZF.modelsKP W)) v r)
    (th : Theta (kp_pair_l (ZF.modelsKP W)) r θ) (real : Baire_d I (e.map v) (e.map r))
    (ad : AD_d I) (fs : Fseq_space_d I (e.map v) (e.map v) F)
    (compl : ∀ x, N.mem x r → (N.mem x D ↔ ¬N.mem x B)) :
    ∃ μ P : N.Domain, N.mem μ θ ∧ M.IsPowerSetOf (e.map P) (e.map μ) ∧
      (∀ C, M.MemberSubset C (e.map μ) → ∃ c, N.mem c P ∧ e.map c=C) ∧ ∀ α,
      GhClosedPrewellBelow_zhu Z (e.map r) F (e.map B) α ∨ GhClosedPrewellBelow_zhu Z (e.map r) F (e.map D) α →
      M.MemberSubset α (e.map μ) := by
  obtain ⟨δ,dt,bound⟩ := gh_local_prewellorder_bound_zhu Z W e inner nr th real fs compl
  obtain ⟨μ,f,mo,_,le,fn,onto⟩ := gh_seed_norm W nr th dt
  let k := ZF.modelsKP W
  let J := kp_pair_l k
  obtain ⟨id,inj,_⟩ := ZF.exists_identityBijection W J μ
  have ambient := KP.kp_function_from_to_image_l k K e.map e.inj e.full fn
  have upper := (KP.kp_ord_image_l k K e.map e.inj e.full).mp mo
  obtain ⟨P,_,pow⟩ := gh_coded_powerset_ad Z k e real ad upper ambient.1.2
    (Wadge.move_onto W Z e.inj e.full onto) inj
  have sub : N.MemberSubset δ μ := le.elim (fun eq => eq ▸ fun _ h => h) mo.transitive.memberSubset
  exact ⟨μ,P,surjection_below_theta W th mo fn onto,pow,
    fun C cs => (e.full P C).mp ((pow C).mpr cs),
    fun α h i ia => ((image_subset_iff_l e.map e.inj e.full).mpr sub) i (bound α h i ia)⟩

#print axioms gh_local_prewellorder_code_carrier_zhu

end UltimateL.Intro.RankMarker


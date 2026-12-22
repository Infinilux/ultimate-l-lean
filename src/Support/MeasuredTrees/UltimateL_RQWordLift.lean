import UltimateL_SteelOldSupport
import UltimateL_TdMeasuredRepresentation

/-! # From measures on varying finite powers to a single Steel support

The source graph is indexed by the words themselves. A measure at s lives
on P^length(s). Its image is concentrated on the tagged copy of that
power. All tags, the row graph and the prefix map are sets of the model.
-/
namespace UltimateL.Sealing.Measure.Word
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
variable {w P Y p Q S G R T L J : M.Domain}

/-- Put the tagged copy of the k-th power into Y. -/
set_predicate LiftRow / liftRow_m (P Y k μ ν) in M using (kp_pair_l (ZF.modelsKP Z)) :=
  ⟪∃ X, Rq_words_d(k,P,X) ∧ ∀ A, A ∈ ν ↔ A ⊆ Y ∧
    ∃ B ∈ μ, ∀ a, a ∈ B ↔ a ∈ X ∧ ∃ b ∈ A, kpair0_sat_l(b,k,a)⟫

variable {k l X U V μ ν : M.Domain}

include Z in
theorem lift_exists (tag : TaggedPrefix (M := M) w P Y p) (hk : M.mem k w)
    (words : Rq_words_d k P X) (u : FilterZF.Maximal_d (ℳ := M) X μ)
    (c : CompleteOn (M := M) T μ) :
    ∃ ν, LiftRow (M := M) P Y k μ ν ∧ FilterZF.Maximal_d (ℳ := M) Y ν ∧
      CompleteOn (M := M) T ν := by
  obtainₛ (point) i,fi,law := ⟪a ∈ X ↦ b ∈ Y | kpair0_sat_l(b,k,a)⟫ using I
  case value =>
    intro a ha
    obtain ⟨b,hb⟩ := I.total k a
    exact ⟨b,tag.1 k a b hk ((words a).mp ha) hb,hb,fun _ h => I.unique hb h⟩
  have fn := fn0_of_function_l K fi
  obtain ⟨ν,push,v⟩ := ed_push_measure_l Z u fn
  refine ⟨ν,⟨X,words,fun A => (push A).trans ?_⟩,v,completeOn_pushforward Z u.1 c fn push⟩
  refine and_congr_right fun sub => exists_congr fun B => and_congr_right fun _ =>
    forall_congr' fun a => iff_congr Iff.rfl (and_congr_right fun ha => ?_)
  exact exists_congr fun b => and_congr_right fun _ =>
    ⟨fun e => ((law a b).mp e).2, fun h => (law a b).mpr ⟨ha,h⟩⟩

include Z in
theorem LiftRow.unique (h : LiftRow (M := M) P Y k μ U)
    (h' : LiftRow (M := M) P Y k μ V) : U = V := by
  obtain ⟨B,b,r⟩ := h
  obtain ⟨D,d,t⟩ := h'
  have eq := Z.1.eq_of_same_members B D fun a => (b a).trans (d a).symm
  subst D
  exact Z.1.eq_of_same_members _ _ fun A => (r A).trans (t A).symm

include Z in
theorem LiftRow.image (tag : TaggedPrefix (M := M) w P Y p) (hk : M.mem k w)
    (words : Rq_words_d k P X) (u : FilterZF.Maximal_d (ℳ := M) X μ)
    (h : LiftRow (M := M) P Y k μ ν) {B : M.Domain} (hb : M.mem B μ) :
    ∃ A, M.mem A ν ∧ ∀ y, M.mem y A → ∃ a, M.mem a B ∧ KPair_d M y k a := by
  obtain ⟨D,d,r⟩ := h
  have eq := Z.1.eq_of_same_members D X fun a => (d a).trans (words a).symm
  subst D
  obtainₛ A,law := ⟪y ∈ Y | ∃ a ∈ B, kpair0_sat_l(y,k,a)⟫
  refine ⟨A,(r A).mpr ⟨fun y hy => ((law y).mp hy).1,B,hb,?_⟩,
    fun y hy => ((law y).mp hy).2⟩
  intro a
  constructor
  · intro ha
    obtain ⟨y,hy⟩ := I.total k a
    have ax := u.1.1 B hb a ha
    exact ⟨ax,y,(law y).mpr ⟨tag.1 _ _ _ hk ((words a).mp ax) hy,a,ha,hy⟩,hy⟩
  · rintro ⟨_,y,hy,ya⟩
    obtain ⟨_,b,hb',yb⟩ := (law y).mp hy
    exact (I.injective yb ya).2 ▸ hb'

theorem prefix_edge {s t a b : M.Domain} (tag : TaggedPrefix (M := M) w P Y p)
    (hk : M.mem k w) (hl : M.mem l w) (succ : M.SuccessorOf l k)
    (fs : Fn0_d k P s) (ft : Fn0_d l P t) (st : M.MemberSubset s t)
    (as' : KPair_d M a k s) (bt : KPair_d M b l t) :
    Rd_entry_d (M := M) b a p := by
  refine tag.2 _ _ _ _ _ _ hl hk succ ft fs ?_ bt as'
  intro i hi y
  constructor
  · rintro ⟨q,hq,qs⟩
    exact ⟨q,hq,st q qs⟩
  · intro e
    obtain ⟨z,_,q,hq,qs⟩ := fs.2.1 i hi
    have eq := unique_edge ft e ⟨q,hq,st q qs⟩
    exact eq.symm ▸ (show Rd_entry_d (M := M) i z s from ⟨q,hq,qs⟩)

include Z in
theorem projects (tag : TaggedPrefix (M := M) w P Y p)
    (hk : M.mem k w) (hl : M.mem l w) (succ : M.SuccessorOf l k)
    (a : LiftRow (M := M) P Y k μ U) (b : LiftRow (M := M) P Y l ν V)
    (pr : Rq_project_at_d P k l μ ν)
    {D : M.Domain} (words : Rq_words_d l P D) (v : FilterZF.Maximal_d (ℳ := M) D ν) :
    Projects (M := M) U V p := by
  obtain ⟨X',xs,eq⟩ := a
  obtain ⟨X₀,D₀,ws,ds,read⟩ := pr
  have ex := Z.1.eq_of_same_members X₀ X' fun t => (ws t).trans (xs t).symm
  have ed := Z.1.eq_of_same_members D₀ D fun t => (ds t).trans (words t).symm
  subst X₀ D₀
  intro A ha
  obtain ⟨_,B,hb,pull⟩ := (eq A).mp ha
  obtain ⟨E,he,h⟩ := read B (fun t ht => ((pull t).mp ht).1)
  obtain ⟨L',large,im⟩ := b.image Z tag hl words v (h.mp hb)
  refine ⟨L',large,?_⟩
  intro y hy
  obtain ⟨t,ht,yt⟩ := im y hy
  obtain ⟨td,s,hs,st⟩ := (he t).mp ht
  obtain ⟨sx,z,hz,zs⟩ := (pull s).mp hs
  exact ⟨z,hz,prefix_edge tag hk hl succ ((xs s).mp sx) ((words t).mp td) st zs yt⟩

end UltimateL.Sealing.Measure.Word

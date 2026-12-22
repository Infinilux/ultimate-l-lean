import UltimateL_Intro_Basis

/-!
# Real codes for closed subsets of three copies of Baire space

A closed relation is read by excluding its bad basic boxes. The
definition of a code is bounded; an inner model containing the reals can
choose the numbering in advance, and then read *all* ambient closed
relations through this one numbering.
-/

namespace UltimateL.Intro.Wadge
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

set_predicate Triple / triple_m (H x y z) in M :=
  ⟪∃ q, kpair0_sat_l(q,y,z) ∧ rd_entry0_sat_l(x,q,H)⟫

set_predicate EmptyBox / emptyBox_m (R H s t u) in M :=
  ⟪∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, s ⊆ x → t ⊆ y → u ⊆ z → ¬Triple(H,x,y,z)⟫

/-- Relative closedness in the product R³; only triples of reals matter. -/
def Closed (R T H : M.Domain) : Prop :=
  ∀ x, M.mem x R → ∀ y, M.mem y R → ∀ z, M.mem z R →
    ¬Triple (M := M) H x y z →
    ∃ s, M.mem s T ∧ ∃ t, M.mem t T ∧ ∃ u, M.mem u T ∧
      M.MemberSubset s x ∧ M.MemberSubset t y ∧ M.MemberSubset u z ∧
      EmptyBox (M := M) R H s t u

set_predicate Index / index_m (U V E s t u i) in M :=
  ⟪∃ q ∈ U, ∃ p ∈ V, kpair0_sat_l(q,t,u) ∧ kpair0_sat_l(p,s,q) ∧ rd_entry0_sat_l(p,i,E)⟫

theorem index_delta {k} (U V E s t u i : Term k) : (index_m U V E s t u i).IsDelta0 :=
  .existsMem _ <| .existsMem _ <| .conj (kpair0_delta_l ..) <|
    .conj (kpair0_delta_l ..) (rd_entry0_delta_l ..)

set_predicate Decodes / decodes_m (w T U V E d c x y z) in M :=
  ⟪∀ s ∈ T, ∀ t ∈ T, ∀ u ∈ T, ∀ i ∈ w,
    s ⊆ x → t ⊆ y → u ⊆ z → Index(U,V,E,s,t,u,i) → ¬rd_entry0_sat_l(i,d,c)⟫

theorem decodes_delta {k} (w T U V E d c x y z : Term k) :
    (decodes_m w T U V E d c x y z).IsDelta0 :=
  .forallMem _ <| .forallMem _ <| .forallMem _ <| .forallMem _ <|
    .imp (.atom ..) <| .imp (.atom ..) <| .imp (.atom ..) <|
      .imp (index_delta ..) (.neg (rd_entry0_delta_l ..))

def Read (b : Basis M) (c x y z : M.Domain) : Prop :=
  Decodes (M := M) b.w b.T b.U b.V b.E b.d c x y z

section Coding
variable {Z : M.Models ZF} {b : Basis M} {R H s t u : M.Domain}

theorem Basis.Valid.number (h : b.Valid Z R)
    (hs : M.mem s b.T) (ht : M.mem t b.T) (hu : M.mem u b.T) :
    ∃ i, M.mem i b.w ∧ Index (M := M) b.U b.V b.E s t u i := by
  let I := kp_pair_l (ZF.modelsKP Z)
  obtain ⟨q,hq⟩ := I.total t u
  obtain ⟨p,hp⟩ := I.total s q
  have qu := (h.two q).mpr ⟨t,ht,u,hu,hq⟩
  have pv := (h.three p).mpr ⟨s,hs,q,qu,hp⟩
  obtain ⟨i,hi,pi⟩ := h.index.1.2.2 p pv
  exact ⟨i,hi,q,qu,p,pv,hq,hp,pi⟩

theorem Basis.Valid.inj (h : b.Valid Z R) {s' t' u' i}
    (a : Index (M := M) b.U b.V b.E s t u i) (a' : Index (M := M) b.U b.V b.E s' t' u' i) :
    s = s' ∧ t = t' ∧ u = u' := by
  obtain ⟨q,_,p,_,hq,hp,pi⟩ := a
  obtain ⟨q',_,p',_,hq',hp',pi'⟩ := a'
  obtain rfl := h.index.2 p p' i pi pi'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M hp hp'
  exact ⟨rfl,kpair_injective_l M hq hq'⟩

theorem code_closed (h : b.Valid Z R) (closed : Closed (M := M) R b.T H) :
    ∃ c, M.mem c R ∧ ∀ x, M.mem x R → ∀ y, M.mem y R → ∀ z, M.mem z R →
      (Read b c x y z ↔ Triple (M := M) H x y z) := by
  let T := b.T
  let U := b.U
  let V := b.V
  let E := b.E
  let w := b.w
  obtainₛ X, law := ⟪i ∈ w | ∃ s ∈ T, ∃ t ∈ T, ∃ u ∈ T,
    Index(U,V,E,s,t,u,i) ∧ EmptyBox(R,H,s,t,u)⟫
  obtain ⟨e,step,he⟩ := h.reals.1.1.2 _ h.digit
  have ne : b.d ≠ e := fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) e (eq ▸ step.predecessor_mem)
  obtain ⟨c,hc⟩ := Category.char_exists Z h.digit he X
  refine ⟨c,(h.reals.2 c).mpr (fn0_function_l _ hc.1),fun x hx y hy z hz => ⟨?_,?_⟩⟩
  · intro read
    apply Classical.byContradiction
    intro no
    obtain ⟨s,hs,t,ht,u,hu,sx,ty,uz,bad⟩ := closed x hx y hy z hz no
    obtain ⟨i,hi,idx⟩ := h.number hs ht hu
    exact read s hs t ht u hu i hi sx ty uz idx
      ((hc.digit ne hi).mpr ((law i).mpr ⟨hi,s,hs,t,ht,u,hu,idx,bad⟩))
  · intro tr s _ t _ u _ i hi sx ty uz idx hit
    obtain ⟨_,s',_,t',_,u',_,idx',bad⟩ := (law i).mp ((hc.digit ne hi).mp hit)
    obtain ⟨rfl,rfl,rfl⟩ := h.inj idx idx'
    exact bad x hx y hy z hz sx ty uz tr


end Coding

variable (Z : M.Models ZF) (ZN : N.Models ZF) {e : N.Domain → M.Domain} (inner : Im_d e)
    {b : Basis N} {r : N.Domain} {w T H : M.Domain}

include Z ZN in
theorem read_absolute_full (inj : Function.Injective e)
    (full : ∀ a y, M.mem y (e a) ↔ ∃ x, N.mem x a ∧ e x = y)
    (b : Basis N) (c x y z : N.Domain) :
    Read b c x y z ↔ Read (b.map e) (e c) (e x) (e y) (e z) := by
  let ρ : Env N 10 := ⟨fun i => [b.w,b.T,b.U,b.V,b.E,b.d,c,x,y,z].get i, fun _ => c⟩
  exact (decodes_sat_l ZN.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
      (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9)).symm.trans
    ((delta0_image_l e inj full (decodes_delta ..) ρ).trans
      (decodes_sat_l Z.1 (image_env_l e ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3)
        (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9)))

include Z ZN inner in
theorem read_absolute (b : Basis N) (c x y z : N.Domain) :
    Read b c x y z ↔ Read (b.map e) (e c) (e x) (e y) (e z) :=
  read_absolute_full Z ZN inner.inj inner.full b c x y z

/-- The code is a real of the smaller model, even though the ambient
closed set H is not assumed to be the image of anything. -/
theorem read_closed_full (inj : Function.Injective e)
    (full : ∀ a y, M.mem y (e a) ↔ ∃ x, N.mem x a ∧ e x = y)
    (h : b.Valid ZN r)
    (reals : Baire_d (kp_pair_l (ZF.modelsKP Z)) w (e r))
    (finite : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) w w T)
    (closed : Closed (M := M) (e r) T H) :
    ∃ c, N.mem c r ∧ ∀ x, N.mem x r → ∀ y, N.mem y r → ∀ z, N.mem z r →
      (Read b c x y z ↔ Triple (M := M) H (e x) (e y) (e z)) := by
  have k := h.map_full Z ZN inj full reals
  obtain rfl := reals.1.eq_l Z.1 k.reals.1
  obtain rfl := Z.1.eq_of_same_members T (e b.T) (fun t => (finite t).trans (k.finite t).symm)
  obtain ⟨c,hc,law⟩ := code_closed k closed
  obtain ⟨d,hd,rfl⟩ := (full r c).mp hc
  have mem {x} (hx : N.mem x r) := (image_member_l e inj full).mpr hx
  exact ⟨d,hd,fun x hx y hy z hz => (read_absolute_full Z ZN inj full b d x y z).trans
    (law (e x) (mem hx) (e y) (mem hy) (e z) (mem hz))⟩

include inner in
/-- The code is a real of the smaller model, even though the ambient
closed set H is not assumed to be the image of anything. -/
theorem read_closed (h : b.Valid ZN r)
    (reals : Baire_d (kp_pair_l (ZF.modelsKP Z)) w (e r))
    (finite : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) w w T)
    (closed : Closed (M := M) (e r) T H) :
    ∃ c, N.mem c r ∧ ∀ x, N.mem x r → ∀ y, N.mem y r → ∀ z, N.mem z r →
      (Read b c x y z ↔ Triple (M := M) H (e x) (e y) (e z)) :=
  read_closed_full Z ZN inner.inj inner.full h reals finite closed

end UltimateL.Intro.Wadge

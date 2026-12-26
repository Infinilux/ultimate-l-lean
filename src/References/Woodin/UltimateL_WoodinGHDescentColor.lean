import UltimateL_WoodinGHHeadColor
import UltimateL_WoodinGHNativeBitFlip

/-! Internal Martin–Monk head construction. From ordinary AD, choice
of reals, and one genuine descending sequence, this builds an actual
real subset with single-bit switch behavior. Regularity is not used. -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Descriptive Internal
open UltimateL.Sealing.Reduction UltimateL.Intro.Category UltimateL.Intro.Wadge
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

def GhNativeBitColor (w R d Head : M.Domain) : Prop :=
  ∀ n, M.mem n w → ∀ r s, M.mem r R → M.mem s R →
      (∀ i, M.mem i w → i ≠ n → (Rd_entry_d (M := M) i d r ↔ Rd_entry_d (M := M) i d s)) →
      (Rd_entry_d (M := M) n d r ↔ ¬ Rd_entry_d (M := M) n d s) →
      (M.mem r Head ↔ ¬ M.mem s Head)

set_option maxHeartbeats 1000000 in
theorem gh_actual_descent_color {w R P Q : M.Domain} (real : Baire_d I w R)
    (AD : AD_d I) (choice : Rcc_d I w R) (desc : InternalWadgeDescent Z w R P Q)
    {d : M.Domain} :
    ∃ Head, M.MemberSubset Head R ∧ GhNativeBitColor w R d Head := by
  obtain ⟨z,zero,zw⟩ := real.1.1.1
  obtain ⟨e,ez,_⟩ := real.1.1.2 z zw
  obtain ⟨Y,J,space,jf,pos⟩ := gh_select_delayed_maps Z real AD choice desc z
  obtain ⟨Y',N,space',nf,neg⟩ := gh_select_delayed_maps Z real AD choice desc e
  have eq : Y' = Y := Z.1.eq_of_same_members Y' Y (fun f => (space' f).trans (space f).symm)
  subst Y'
  have sig {tag i f : M.Domain} (h : GhSignedEdge Z w R P Q tag i f) : GhOneDelay Z w R f := by
    obtain ⟨_,_,_,_,_,_,_,_,_,law⟩ := h
    exact law.1
  have slow i f (h : Rd_entry_d (M := M) i f J ∨ Rd_entry_d (M := M) i f N) : GhOneDelay Z w R f :=
    h.elim (fun one => sig (pos i f one)) (fun one => sig (neg i f one))
  have law {tag i j a b f x y : M.Domain} (edge : GhSignedEdge Z w R P Q tag i f)
      (ji : M.SuccessorOf j i) (ia : Rd_entry_d (M := M) i a Q) (jb : Rd_entry_d (M := M) j b Q)
      (xy : Rd_entry_d (M := M) x y f) :
      ((∀ u, ¬ M.mem u tag) ↔ (M.mem x b ↔ M.mem y a)) := by
    obtain ⟨j',_,ji',a',_,b',_,ia',jb',slow,law⟩ := edge
    obtain rfl := ji.eq Z.1 ji'
    obtain rfl := desc.1.1.2 _ _ _ ia ia'
    obtain rfl := desc.1.1.2 _ _ _ jb jb'
    exact law x (slow.1.input_mem_of_pairMember xy) y (slow.1.output_mem_of_pairMember xy) xy
  obtain ⟨a,_,za⟩ := desc.1.2.2 z zw
  obtain ⟨Head,sub,head⟩ := gh_bit_head_exists Z real (d := d) (z := z) (A := a) zw jf nf slow
  let good (r L : M.Domain) := GhBitSolution Z w R Y r d J N L
  have solve (r : M.Domain) (_ : M.mem r R) : ∃ L, M.IsSetFunctionFromTo I L w R ∧ good r L := by
    obtain ⟨L,h⟩ := gh_bit_solution_exists Z real (r := r) (d := d) jf nf slow
    exact ⟨L,h.1,h⟩
  let actual (r L : M.Domain) := M.mem r R ∧ good r L
  have solve' (r : M.Domain) (rr : M.mem r R) : ∃ L, M.IsSetFunctionFromTo I L w R ∧ actual r L := by
    obtain ⟨L,lf,h⟩ := solve r rr
    exact ⟨L,lf,rr,h⟩
  have selected (r i : M.Domain) (iw : M.mem i w) :=
    (gh_select_one_bit Z (r := r) (d := d) jf nf).1 i iw
  refine ⟨Head,sub,gh_native_delay_bit_flip Z real desc.1 zero zw actual solve' ?_ ?_ ?_⟩
  · intro r L a' x act za' zx
    obtain rfl := desc.1.1.2 _ _ _ za za'
    exact head r act.1 L act.2 x zx
  · intro r L i j a' b x y act ji ia jb ix jy
    have iw := act.2.1.input_mem_of_pairMember ix
    have jw := act.2.1.input_mem_of_pairMember jy
    obtain ⟨f,fy,tag⟩ := selected r i iw
    have yx := act.2.2 i iw j jw ji f fy tag y (act.2.1.output_mem_of_pairMember jy)
      x (act.2.1.output_mem_of_pairMember ix) jy ix
    rcases tag with ⟨bit,h⟩|⟨bit,h⟩
    · have equal := (law (pos i f h) ji ia jb yx).mp zero
      exact (equal.symm.trans ⟨fun h' => iff_of_true bit h',fun h' => h'.mp bit⟩)
    · have no := fun equal => (law (neg i f h) ji ia jb yx).mpr equal z ez.predecessor_mem
      exact ⟨fun xa => iff_of_false bit (fun yb => no (iff_of_true yb xa)),
        fun h => Classical.byContradiction (fun xa => no (iff_of_false (fun yb => bit (h.mpr yb)) xa))⟩
  · intro r s L H i j p q x y u v hr hs bSame ji pw qp ix iy ju jv different
    have iw := hr.2.1.input_mem_of_pairMember ix
    have jw := hr.2.1.input_mem_of_pairMember ju
    obtain ⟨f,fy,tag⟩ := selected r i iw
    have tag' : GhBitSelect (M := M) s d J N i f :=
      tag.elim (fun a => .inl ⟨bSame.mp a.1,a.2⟩) (fun a => .inr ⟨fun h => a.1 (bSame.mpr h),a.2⟩)
    have sg := slow i f (tag.elim (fun a => .inl a.2) (fun a => .inr a.2))
    obtain ⟨q',q'p,q'w⟩ := real.1.1.2 p pw
    obtain rfl := q'p.eq Z.1 qp
    exact sg.2 p pw q' q'w q'p u (hr.2.1.output_mem_of_pairMember ju)
      v (hs.2.1.output_mem_of_pairMember jv) x (hr.2.1.output_mem_of_pairMember ix)
      y (hs.2.1.output_mem_of_pairMember iy)
      (hr.2.2 i iw j jw ji f fy tag u (hr.2.1.output_mem_of_pairMember ju)
        x (hr.2.1.output_mem_of_pairMember ix) ju ix)
      (hs.2.2 i iw j jw ji f fy tag' v (hs.2.1.output_mem_of_pairMember jv)
        y (hs.2.1.output_mem_of_pairMember iy) jv iy) different

#print axioms gh_actual_descent_color
end UltimateL.Intro.WeakCollapse

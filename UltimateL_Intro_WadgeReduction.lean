import UltimateL_Intro_ClosedTriples

/-!
# The Wadge comparison step

In the comparison game one side plays x ∈ R and the other a pair
(y,z) ∈ R². We only use the closed graph of a winning continuous
response, total on the opponent's moves. No function or strategy
is assumed to belong to the smaller model.
-/

namespace UltimateL.Intro.Wadge
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

/-- Either the relation Q restricted to R² reduces to B, or the
complement of B reduces to that relation. Only totality and the payoff
condition are used, so the graphs need not be singleton-valued. -/
def Alternative (R T B Q : M.Domain) : Prop :=
  ∃ H, Closed (M := M) R T H ∧
    (((∀ y, M.mem y R → ∀ z, M.mem z R → ∃ x, M.mem x R ∧ Triple (M := M) H x y z) ∧
      (∀ x, M.mem x R → ∀ y, M.mem y R → ∀ z, M.mem z R →
        Triple (M := M) H x y z → (M.mem x B ↔ Rd_entry_d y z Q))) ∨
     ((∀ x, M.mem x R → ∃ y, M.mem y R ∧ ∃ z, M.mem z R ∧ Triple (M := M) H x y z) ∧
      (∀ x, M.mem x R → ∀ y, M.mem y R → ∀ z, M.mem z R →
        Triple (M := M) H x y z → (M.mem x B ↔ ¬Rd_entry_d y z Q))))

set_predicate Pull / pull_m (w T U V E d R B c y z) in M :=
  ⟪∃ x ∈ R, x ∈ B ∧ Decodes(w,T,U,V,E,d,c,x,y,z)⟫

def Rep (b : Basis M) (R B c y z : M.Domain) : Prop :=
  Pull (M := M) b.w b.T b.U b.V b.E b.d R B c y z

variable (Z : M.Models ZF) (ZN : N.Models ZF)
    {e : N.Domain → M.Domain} (inner : Im_d e)
    {b : Basis N} {r a q : N.Domain} {w T H B Q : M.Domain}

include inner in
theorem reverse_mem (h : b.Valid ZN r)
    (reals : Baire_d (kp_pair_l (ZF.modelsKP Z)) w (e r))
    (finite : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) w w T)
    (sub : M.MemberSubset B (e r))
    (closed : Closed (M := M) (e r) T H)
    (total : ∀ x, M.mem x (e r) → ∃ y, M.mem y (e r) ∧ ∃ z, M.mem z (e r) ∧
      Triple (M := M) H x y z)
    (win : ∀ x, M.mem x (e r) → ∀ y, M.mem y (e r) → ∀ z, M.mem z (e r) →
      Triple (M := M) H x y z → (M.mem x B ↔ ¬Rd_entry_d y z (e q))) :
    ∃ a, e a = B := by
  obtain ⟨c,_,law⟩ := read_closed Z ZN inner h reals finite closed
  let v := b.w
  let F := b.T
  let U := b.U
  let V := b.V
  let E := b.E
  let d := b.d
  obtainₛ a,ha := ⟪x ∈ r | ∃ y ∈ r, ∃ z ∈ r,
    Decodes(v,F,U,V,E,d,c,x,y,z) ∧ ¬rd_entry0_sat_l(y,z,q)⟫
  have mem {x} (hx : N.mem x r) := (image_member_l e inner.inj inner.full).mpr hx
  have edge y z := image_entry_iff_l e inner.inj inner.full (KP.exists_pair (ZF.modelsKP ZN))
    Z.1 y z q
  refine ⟨a,Z.1.eq_of_same_members (e a) B fun x => ⟨?_,?_⟩⟩
  · intro xa
    obtain ⟨x',hx,rfl⟩ := (inner.full a _).mp xa
    obtain ⟨xr,y,hy,z,hz,ok,no⟩ := (ha x').mp hx
    exact (win _ (mem xr) _ (mem hy) _ (mem hz) ((law x' xr y hy z hz).mp ok)).mpr
      (fun edge' => no ((edge y z).mpr edge'))
  · intro xb
    obtain ⟨x',hx,rfl⟩ := (inner.full r _).mp (sub x xb)
    obtain ⟨y,hy,z,hz,ok⟩ := total _ (mem hx)
    obtain ⟨u,hu,rfl⟩ := (inner.full r y).mp hy
    obtain ⟨t,ht,rfl⟩ := (inner.full r z).mp hz
    exact (inner.full a _).mpr ⟨x',(ha x').mpr ⟨hx,u,hu,t,ht,
      (law x' hx u hu t ht).mpr ok, fun edge' =>
        (win _ (mem hx) _ hy _ hz ok).mp xb ((edge u t).mp edge')⟩,rfl⟩

include inner in
theorem forward_code (h : b.Valid ZN r)
    (reals : Baire_d (kp_pair_l (ZF.modelsKP Z)) w (e r))
    (finite : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) w w T)
    (closed : Closed (M := M) (e r) T H)
    (total : ∀ y, M.mem y (e r) → ∀ z, M.mem z (e r) →
      ∃ x, M.mem x (e r) ∧ Triple (M := M) H x y z)
    (win : ∀ x, M.mem x (e r) → ∀ y, M.mem y (e r) → ∀ z, M.mem z (e r) →
      Triple (M := M) H x y z → (M.mem x (e a) ↔ Rd_entry_d y z Q)) :
    ∃ c, N.mem c r ∧ ∀ y, N.mem y r → ∀ z, N.mem z r →
      (Rep b r a c y z ↔ Rd_entry_d (e y) (e z) Q) := by
  obtain ⟨c,hc,law⟩ := read_closed Z ZN inner h reals finite closed
  have mem {x} (hx : N.mem x r) := (image_member_l e inner.inj inner.full).mpr hx
  refine ⟨c,hc,fun y hy z hz => ⟨?_,?_⟩⟩
  · rintro ⟨x,hx,xa,ok⟩
    exact (win _ (mem hx) _ (mem hy) _ (mem hz) ((law x hx y hy z hz).mp ok)).mp
      ((image_member_l e inner.inj inner.full).mpr xa)
  · intro yz
    obtain ⟨x,hx,ok⟩ := total _ (mem hy) _ (mem hz)
    obtain ⟨x',hx',rfl⟩ := (inner.full r x).mp hx
    exact ⟨x',hx',(image_member_l e inner.inj inner.full).mp
      ((win _ hx _ (mem hy) _ (mem hz) ok).mpr yz),(law x' hx' y hy z hz).mpr ok⟩

end UltimateL.Intro.Wadge

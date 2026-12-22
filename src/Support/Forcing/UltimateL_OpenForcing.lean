import UltimateL_Intro_BaireMatrix
import UltimateL_RelativeTrace
import YesMetaZFC.Model.Forcing.Maximum.Bounded

/-!
# Open set forcing for the reverse implication of §3.2

We use *all* nonempty open sets and order by inclusion, with the whole
carrier as zero marker. No separation axiom, external standardness of
the model or compactness of the space is used. The value chosen at a
coordinate of the generic real is locally fixed by the continuous map.
-/

namespace UltimateL.Sealing
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro
universe u v
variable {M : Structure.{u}} {w R X τ P U f : M.Domain}

/-- An internal copy of the partial order of nonempty opens. -/
structure OpenPoset (X τ P U : M.Domain) : Prop where
  top : Topology (M := M) X τ
  carrier : ∀ p, M.mem p P ↔ M.mem p τ ∧ ∃ x, M.mem x p
  order : ∀ p q, Entry_d M p q U ↔ M.mem p P ∧ M.mem q P ∧ M.MemberSubset p q

variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

include Z in
theorem open_poset (h : Topology (M := M) X τ) :
    ∃ P U, OpenPoset (M := M) X τ P U := by
  obtainₛ P, hP := ⟪p ∈ τ | ∃ x, x ∈ p⟫
  obtainₛ U, _rel, hU := ⟪p, q ∈ P | p ⊆ q⟫ using (I)
  exact ⟨P,U,h,hP,hU⟩

include Z in
theorem empty_baire (w R A f : M.Domain) (h : Topology (M := M) X τ)
    (empty : ¬ ∃ x, M.mem x X) :
    ∃ F, BaireCertificate (M := M) w R A X τ f F := by
  have hx := h.1.1
  obtainₛ F, hF, _graph := ⟪w ↦ X ∈ τ⟫ using (I) via hx
  refine ⟨F,⟨fn0_of_function_l (ZF.modelsKP Z) hF,?_⟩, X,hx,?_⟩
  · exact fun _ _ _ _ _ p hp x xp => (empty ⟨x,h.1.2.1 p hp x xp⟩).elim
  · exact fun x h' => (empty ⟨x,h'⟩).elim

namespace OpenPoset
variable (o : OpenPoset (M := M) X τ P U)
include o

include Z in
theorem cond : Cond_order_d M P U P where
  refl p hp := (o.order p p).mpr ⟨hp,hp,fun _ h => h⟩
  trans p q r hp _ hr pq qr := (o.order p r).mpr
    ⟨hp,hr,fun x hx => ((o.order q r).mp qr).2.2 x (((o.order p q).mp pq).2.2 x hx)⟩
  zero p _ rel := (KP.mem_irrefl_d (ZF.modelsKP Z) P ((o.order p P).mp rel).2.1).elim

theorem subset {p} (hp : M.mem p P) : M.MemberSubset p X :=
  o.top.1.2.1 p ((o.carrier p).mp hp).1

theorem common {p q x} (hp : M.mem p P) (hq : M.mem q P)
    (xp : M.mem x p) (xq : M.mem x q) :
    ∃ r, M.mem r P ∧ M.mem x r ∧ Entry_d M r p U ∧ Entry_d M r q U := by
  obtain ⟨r,hr,hr'⟩ := o.top.1.2.2 p ((o.carrier p).mp hp).1 q ((o.carrier q).mp hq).1
  have xr := (hr' x (o.subset hp x xp)).mpr ⟨xp,xq⟩
  have h := (o.carrier r).mpr ⟨hr,x,xr⟩
  have sub y hy := (hr' y (o.subset h y hy)).mp hy
  exact ⟨r,h,xr,(o.order _ _).mpr ⟨h,hp,fun y hy => (sub y hy).1⟩,
    (o.order _ _).mpr ⟨h,hq,fun y hy => (sub y hy).2⟩⟩

theorem maximum {G} (g : Generic_d M P U P G) : G X := by
  obtain ⟨p,gp⟩ := g.inhabited
  have hp := (g.proper p gp).1
  obtain ⟨x,xp⟩ := ((o.carrier p).mp hp).2
  have hx := (o.carrier X).mpr ⟨o.top.1.1,x,o.subset hp x xp⟩
  exact g.upward p X gp hx ((o.order _ _).mpr ⟨hp,hx,o.subset hp⟩)

include Z in
theorem compatible (count : ∃ enum : Nat → M.Domain, Function.Surjective enum)
    {p q x} (hp : M.mem p P) (hq : M.mem q P)
    (xp : M.mem x p) (xq : M.mem x q) :
    ∃ G, Generic_d M P U P G ∧ G p ∧ G q := by
  obtain ⟨r,hr,_,rp,rq⟩ := o.common hp hq xp xq
  obtain ⟨e,he⟩ := count
  obtain ⟨G,g,gr⟩ := internal_generic_l (o.cond Z) e he hr
    (fun h => KP.mem_irrefl_d (ZF.modelsKP Z) P (h ▸ hr))
  exact ⟨G,g,g.upward _ _ gr hp rp,g.upward _ _ gr hq rq⟩

end OpenPoset

/-- An open condition on which the ith coordinate is constantly j. -/
set_predicate ConstantOn / constantOn_m (R f i j p) in M :=
  ⟪∀ x ∈ p, ∃ r ∈ R, rd_entry0_sat_l(x,r,f) ∧ rd_entry0_sat_l(i,j,r)⟫

/-- The generic filter H selects the coordinates of one real. -/
set_predicate Selected / selected_m (w R f H b) in M :=
  ⟪fn0_sat_l(w,w,b) ∧ ∀ i ∈ w, ∀ j ∈ w,
    rd_entry0_sat_l(i,j,b) ↔ ∃ p ∈ H, ConstantOn(R,f,i,j,p)⟫

namespace OpenPoset
variable (o : OpenPoset (M := M) X τ P U)
    (cont : Continuous (M := M) w R X τ f)
    (reals : Baire_d I w R)
include o cont

theorem shrink {p x r i j} (hp : M.mem p P) (xp : M.mem x p)
    (hr : M.mem r R) (fx : Rd_entry_d (M := M) x r f)
    (hi : M.mem i w) (hj : M.mem j w) (ij : Rd_entry_d (M := M) i j r) :
    ∃ q, M.mem q P ∧ M.mem x q ∧ Entry_d M q p U ∧ ConstantOn (M := M) R f i j q := by
  obtain ⟨d,hd,read⟩ := cont.2 i hi j hj
  have xd := (read x (o.subset hp x xp)).mpr ⟨r,hr,fx,ij⟩
  obtain ⟨q,hq,xq,qp,qd⟩ := o.common hp ((o.carrier d).mpr ⟨hd,x,xd⟩) xp xd
  exact ⟨q,hq,xq,qp,fun y hy =>
    (read y (o.subset hq y hy)).mp (((o.order q d).mp qd).2.2 y hy)⟩

include reals in
theorem generic_coordinate {G} (g : Generic_d M P U P G) {i} (hi : M.mem i w) :
    ∃ j, M.mem j w ∧ (∃ p, G p ∧ ConstantOn (M := M) R f i j p) ∧
      ∀ k, M.mem k w → (∃ q, G q ∧ ConstantOn (M := M) R f i k q) → j = k := by
  obtainₛ D,hD := ⟪p ∈ P | ∃ j ∈ w, ConstantOn(R,f,i,j,p)⟫
  obtain ⟨p,gp⟩ := g.inhabited
  have den : Dense_d M P U P (fun q => M.mem q D) p := by
    rintro q ⟨hq,_⟩
    obtain ⟨x,xq⟩ := ((o.carrier q).mp hq).2
    obtain ⟨r,hr,fx⟩ := cont.1.2.1 x (o.subset hq x xq)
    obtain ⟨j,hj,ij⟩ := (fn0_of_function_l (ZF.modelsKP Z) ((reals.2 r).mp hr)).2.1 i hi
    obtain ⟨s,hs,_,sq,c⟩ := o.shrink cont hq xq hr fx hi hj ij
    exact ⟨s,⟨hs,fun h => KP.mem_irrefl_d (ZF.modelsKP Z) P (h ▸ hs),sq⟩,
      (hD s).mpr ⟨hs,j,hj,c⟩⟩
  obtain ⟨q,gq,hq⟩ := g.meets p gp D den
  obtain ⟨_,j,hj,c⟩ := (hD q).mp hq
  refine ⟨j,hj,⟨q,gq,c⟩,?_⟩
  rintro k hk ⟨s,gs,d⟩
  obtain ⟨t,gt,tq,ts⟩ := g.directed q s gq gs
  have ht := (g.proper t gt).1
  obtain ⟨x,xt⟩ := ((o.carrier t).mp ht).2
  obtain ⟨r,hr,fx,ij⟩ := c x (((o.order t q).mp tq).2.2 x xt)
  obtain ⟨r',hr',fx',ik⟩ := d x (((o.order t s).mp ts).2.2 x xt)
  have eq := cont.1.2.2 x (o.subset ht x xt) r hr r' hr' fx fx'
  exact (fn0_of_function_l (ZF.modelsKP Z) ((reals.2 r).mp hr)).2.2 i hi j hj k hk ij (eq ▸ ik)

end OpenPoset

section Target
variable {N : Structure.{v}} (W : N.Models ZF) (e : FullMap M N)
local_alias "J" => kp_pair_l (ZF.modelsKP W)

include Z W in
theorem constant_map {i j p} :
    ConstantOn (M := N) (e.map R) (e.map f) (e.map i) (e.map j) (e.map p) ↔
    ConstantOn (M := M) R f i j p := by
  have rd := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP Z)) W.1
  constructor
  · intro h x hx
    obtain ⟨s,hs,fx,ij⟩ := h (e.map x) ((e.full p _).mpr ⟨x,hx,rfl⟩)
    obtain ⟨r,hr,rfl⟩ := (e.full R s).mp hs
    exact ⟨r,hr,(rd x r f).mpr fx,(rd i j r).mpr ij⟩
  · intro h y hy
    obtain ⟨x,hx,rfl⟩ := (e.full p y).mp hy
    obtain ⟨r,hr,fx,ij⟩ := h x hx
    exact ⟨e.map r,(e.full R _).mpr ⟨r,hr,rfl⟩,(rd x r f).mp fx,(rd i j r).mp ij⟩

include W in
theorem selected_generic (o : OpenPoset (M := M) X τ P U)
    (cont : Continuous (M := M) w R X τ f) (reals : Baire_d I w R)
    {G} (g : Generic_d M P U P G) (H : N.Domain)
    (gh : ∀ y, N.mem y H ↔ ∃ p, G p ∧ e.map p = y) :
    ∃ b, Selected (M := N) (e.map w) (e.map R) (e.map f) H b := by
  have vals i j :
      (∃ y, N.mem y H ∧ ConstantOn (M := N) (e.map R) (e.map f) (e.map i) (e.map j) y) ↔
        ∃ p, G p ∧ ConstantOn (M := M) R f i j p := by
    constructor
    · rintro ⟨y,hy,c⟩
      obtain ⟨p,gp,rfl⟩ := (gh y).mp hy
      exact ⟨p,gp,(constant_map Z W e).mp c⟩
    · rintro ⟨p,gp,c⟩
      exact ⟨e.map p,(gh _).mpr ⟨p,gp,rfl⟩,(constant_map Z W e).mpr c⟩
  let w' := e.map w
  let R' := e.map R
  let f' := e.map f
  obtainₛ (point) b,hb,read := ⟪i ∈ w' ↦ j ∈ w' |
    j ∈ w' ∧ ∃ p ∈ H, ConstantOn(R',f',i,j,p)⟫ using (J)
  case total =>
    intro i' hi'
    obtain ⟨i,hi,rfl⟩ := (e.full w i').mp hi'
    obtain ⟨j,hj,cn,_⟩ := o.generic_coordinate Z cont reals g hi
    have ej := (e.full w _).mpr ⟨j,hj,rfl⟩
    exact ⟨e.map j,ej,(vals i j).mpr cn⟩
  case unique =>
    rintro i' hi' j' k' ⟨hj',c⟩ ⟨hk',d⟩
    obtain ⟨i,hi,rfl⟩ := (e.full w i').mp hi'
    obtain ⟨j,hj,rfl⟩ := (e.full w j').mp hj'
    obtain ⟨k,hk,rfl⟩ := (e.full w k').mp hk'
    obtain ⟨l,_,_,uniq⟩ := o.generic_coordinate Z cont reals g hi
    exact congrArg e.map ((uniq j hj ((vals i j).mp c)).symm.trans (uniq k hk ((vals i k).mp d)))
  refine ⟨b,fn0_of_function_l (ZF.modelsKP W) hb,?_⟩
  intro i hi j hj
  exact (read i j).trans ((and_iff_right hi).trans (and_iff_right hj))

end Target

end UltimateL.Sealing


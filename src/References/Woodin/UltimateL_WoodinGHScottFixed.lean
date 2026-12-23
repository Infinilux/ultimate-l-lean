import UltimateL_WoodinGHScottOrdinals

/-! Fixed sets of the collapsed diagonal embedding. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {κ U : M.Domain} (choice : GhAlmostChoice Z κ U)
    (ultra : Maximal_d (ℳ := M) κ U)
local_alias "N" => nu_structure_l J (And.left ultra) Z

open UltimateL.Sealing
variable (e : FullMap (N) M) (val : ∀ s : Nu_rep_m J κ,
    GhNuValue (M := M) κ U s.graph (e.map (nu_class_l J ultra.1 s)))

def GhFiber (κ U x : M.Domain) : Prop :=
  ∀ f : Nu_rep_m J κ, ∀ D, M.mem D U →
    (∀ i, M.mem i D → ∃ y, M.mem y x ∧ Rd_entry_d i y f.graph) →
    ∃ y, M.mem y x ∧ ∃ E, M.mem E U ∧ ∀ i, M.mem i E → Rd_entry_d i y f.graph

include choice val in
theorem gh_nu_fixed {T : M.Domain} (tr : M.TransitiveSet T)
    (fiber : ∀ x, M.mem x T → GhFiber Z κ U x)
    {a : M.Domain} {p : (N).Domain} (at' : M.mem a T) (ip : Nu_image_d J ultra.1 a p) :
    e.map p = a := by
  apply Classical.byContradiction
  intro bad
  obtainₛ B,read := ⟪x ∈ T | ∃ y, GhShift(κ,U,x,y) ∧ ¬ GhEqual(y,x)⟫
  obtain ⟨x,xb,min⟩ := KP.mem_minimal_exists_d K ⟨a,(read a).mpr ⟨at',_,
    (gh_shift_iff Z choice ultra e val).mpr ⟨p,ip,rfl⟩,bad⟩⟩
  obtain ⟨xt,y,h,ne⟩ := (read x).mp xb
  obtain ⟨_,⟨g,c,rfl⟩,rfl⟩ := (gh_shift_iff Z choice ultra e val).mp h
  have ih z (zx : M.mem z x) q (iq : Nu_image_d J ultra.1 z q) : e.map q = z :=
    Classical.byContradiction fun no => min z ((read z).mpr ⟨tr x xt z zx,_,
      (gh_shift_iff Z choice ultra e val).mpr ⟨q,iq,rfl⟩,no⟩) zx
  apply ne
  apply Z.1.eq_of_same_members
  intro z
  refine (e.full (nu_class_l J ultra.1 g) z).trans ?_
  constructor
  · rintro ⟨q,m,rfl⟩
    obtain ⟨f,rfl⟩ := Quotient.exists_rep q
    obtain ⟨D,du,d⟩ := m
    have hit i (id : M.mem i D) : ∃ b, M.mem b x ∧ Rd_entry_d i b f.graph := by
      obtain ⟨b,t,ib,it,bt⟩ := d i id
      exact ⟨b,g.function.2 i t x it (c i (ultra.1.1 D du i id)) ▸ bt,ib⟩
    obtain ⟨b,bx,E,eu,r⟩ := fiber x xt f D du hit
    obtain ⟨s,cs⟩ := nu_const_exists_l J Z (κ := κ) b
    have eq := (nu_class_eq_l J ultra.1 s f).mpr ⟨E,eu,fun i ie =>
      ⟨b,b,cs i (ultra.1.1 E eu i ie),r i ie,rfl⟩⟩
    exact (ih b bx _ ⟨s,cs,eq⟩).symm ▸ bx
  · intro zx
    obtain ⟨q,iq⟩ := nu_image_total_l J ultra.1 Z z
    exact ⟨q,(nu_image_member_l J ultra.1 ultra.2.1 iq
      (show Nu_image_d J ultra.1 x (nu_class_l J ultra.1 g) from ⟨g,c,rfl⟩)).mpr zx,ih z zx q iq⟩

include ultra in
theorem gh_small_fiber (ord : M.IsOrdinal κ) (cc : Ed_complete_d κ κ U)
    (x : M.Domain) (xk : M.mem x κ) : GhFiber Z κ U x := by
  intro f D du hit
  apply Classical.byContradiction
  intro bad
  let F := f.graph
  obtainₛ E,_er,read := ⟪b,i ∈ κ | b ∈ x ∧ rd_entry0_sat_l(i,b,F)⟫ using J
  have small : GhSmallRows (M := M) κ U E := by
    intro b _ V vu h
    obtain ⟨i,iv⟩ := ultra.2.1 V vu
    exact bad ⟨b,((read b i).mp (h i iv)).2.2.1,V,vu,
      fun j jv => ((read b j).mp (h j jv)).2.2.2⟩
  obtainₛ g,gf,id := ⟪a ∈ x ↦ b ∈ x | a = b⟫ using J
  obtain ⟨i,di,avoid⟩ := gh_avoid_rows Z ultra cc du small xk (ord.transitive x xk)
    (fn0_of_function_l K gf)
  obtain ⟨b,bx,ib⟩ := hit i di
  exact avoid b b ((id b b).mpr ⟨bx,rfl⟩) ((read b i).mpr
    ⟨ord.transitive x xk b bx,ultra.1.1 D du i di,bx,ib⟩)


include choice val in
theorem gh_nu_moves (ord : M.IsOrdinal κ) (cc : Ed_complete_d κ κ U)
    (np : Ed_nonprincipal_d (M := M) U)
    {p : (N).Domain} (ip : Nu_image_d J ultra.1 κ p) : e.map p ≠ κ := by
  intro eq
  obtainₛ F,ff,id := ⟪a ∈ κ ↦ b ∈ κ | a = b⟫ using J
  let f : Nu_rep_m J κ := ⟨F,ff.1,ff.2.1⟩
  obtain ⟨g,c,rfl⟩ := ip
  have m : (N).mem (nu_class_l J ultra.1 f) (nu_class_l J ultra.1 g) :=
    ⟨κ,ultra.1.2.1,fun i ik => ⟨i,κ,(id i i).mpr ⟨ik,rfl⟩,c i ik,ik⟩⟩
  let a := e.map (nu_class_l J ultra.1 f)
  have ak : M.mem a κ := eq ▸ e.mem.mpr m
  obtain ⟨s,cs⟩ := nu_const_exists_l J Z (κ := κ) a
  have fix := gh_nu_fixed Z choice ultra e val ord.transitive
    (gh_small_fiber Z ultra ord cc) ak
    (show Nu_image_d J ultra.1 a (nu_class_l J ultra.1 s) from ⟨s,cs,rfl⟩)
  obtain ⟨D,du,d⟩ := (nu_class_eq_l J ultra.1 s f).mp (e.inj fix)
  have one i (hi : M.mem i D) : i = a := by
    obtain ⟨x,_,ix,hx,rfl⟩ := d i hi
    exact ((id i x).mp hx).2.trans (s.function.2 i x a ix (cs i (ultra.1.1 D du i hi)))
  obtain ⟨j,jd⟩ := ultra.2.1 D du
  exact np a D (fun i => ⟨one i,fun h => ((one j jd).trans h.symm) ▸ jd⟩) du

#print axioms gh_nu_fixed
#print axioms gh_small_fiber
#print axioms gh_nu_moves
end UltimateL.Intro.RankMarker

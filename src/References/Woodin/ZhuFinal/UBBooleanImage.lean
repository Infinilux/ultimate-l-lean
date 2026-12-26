import UBBooleanFiniteSource
import YesMetaZFC.Model.Forcing.Ground.CheckPool
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (Z : M.Models ZF) (W : N.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "J" => kp_pair_l (ZF.modelsKP W)

include Z W in
theorem bool_entry_image (e : FullMap N M) {a b F : N.Domain} :
    Rd_entry_d a b F ↔ Rd_entry_d (e.map a) (e.map b) (e.map F) :=
  image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1 a b F

include Z W in
theorem bool_wf_down (e : FullMap N M) {A E : N.Domain}
    (wf : Wf_rel_d (e.map A) (e.map E)) : Wf_rel_d A E := by
  intro S sub ne
  have sub' : M.MemberSubset (e.map S) (e.map A) :=
    (image_subset_iff_l e.map e.inj e.full).mpr sub
  obtain ⟨x,xs⟩ := ne
  obtain ⟨a,as',min⟩ := wf (e.map S) sub' ⟨e.map x,e.mem.mpr xs⟩
  obtain ⟨a',a's,rfl⟩ := (e.full S a).mp as'
  exact ⟨a',a's,fun b bs ba=>min (e.map b) (e.mem.mpr bs) ((bool_entry_image Z W e).mp ba)⟩

include Z W in
theorem bool_sem_image (e : FullMap N M) {A E C D x V : N.Domain}
    (sem : Bsem_d J A E C D x V) :
    Bsem_d I (e.map A) (e.map E) (e.map C) (e.map D) (e.map x) (e.map V) := by
  obtain ⟨L,U,lr,ur,vs,vr⟩ := sem
  have lit a : Blit_d J D x a ↔ Blit_d I (e.map D) (e.map x) (e.map a) := by
    constructor
    · rintro ⟨t,eat,tx⟩
      exact ⟨e.map t,(bool_entry_image Z W e).mp eat,(image_subset_iff_l e.map e.inj e.full).mpr tx⟩
    · rintro ⟨t,eat,tx⟩
      obtain ⟨a',t',eat',eq,rfl⟩ := image_entry_pull_l (ZF.modelsKP W) Z.1 e.map e.inj e.full eat
      obtain rfl := e.inj eq
      exact ⟨t',eat',(image_subset_iff_l e.map e.inj e.full).mp tx⟩
  have uni a : Buni_d J C D a ↔ Buni_d I (e.map C) (e.map D) (e.map a) := by
    refine and_congr (not_congr e.mem.symm) (not_congr ?_)
    constructor
    · rintro ⟨t,eat⟩
      exact ⟨e.map t,(bool_entry_image Z W e).mp eat⟩
    · rintro ⟨t,eat⟩
      obtain ⟨a',t',eat',eq,rfl⟩ := image_entry_pull_l (ZF.modelsKP W) Z.1 e.map e.inj e.full eat
      obtain rfl := e.inj eq
      exact ⟨t',eat'⟩
  have lRead a : M.mem a (e.map L) ↔ M.mem a (e.map A) ∧ Blit_d I (e.map D) (e.map x) a := by
    constructor
    · intro al
      obtain ⟨a',a'l,rfl⟩ := (e.full L a).mp al
      exact ⟨e.mem.mpr ((lr a').mp a'l).1,(lit a').mp ((lr a').mp a'l).2⟩
    · rintro ⟨aa,h⟩
      obtain ⟨a',a'a,rfl⟩ := (e.full A a).mp aa
      exact e.mem.mpr ((lr a').mpr ⟨a'a,(lit a').mpr h⟩)
  have uRead a : M.mem a (e.map U) ↔ M.mem a (e.map A) ∧ Buni_d I (e.map C) (e.map D) a := by
    constructor
    · intro au
      obtain ⟨a',a'u,rfl⟩ := (e.full U a).mp au
      exact ⟨e.mem.mpr ((ur a').mp a'u).1,(uni a').mp ((ur a').mp a'u).2⟩
    · rintro ⟨aa,h⟩
      obtain ⟨a',a'a,rfl⟩ := (e.full A a).mp aa
      exact e.mem.mpr ((ur a').mpr ⟨a'a,(uni a').mpr h⟩)
  refine ⟨e.map L,e.map U,lRead,uRead,(image_subset_iff_l e.map e.inj e.full).mpr vs,?_⟩
  intro a aa
  obtain ⟨a',a'a,rfl⟩ := (e.full A a).mp aa
  have step : (∃ b, N.mem b A ∧ Rd_entry_d b a' E ∧ N.mem b V) ↔
      ∃ b, M.mem b (e.map A) ∧ Rd_entry_d b (e.map a') (e.map E) ∧ M.mem b (e.map V) := by
    constructor
    · rintro ⟨b,ba,be,bv⟩
      exact ⟨e.map b,e.mem.mpr ba,(bool_entry_image Z W e).mp be,e.mem.mpr bv⟩
    · rintro ⟨b,ba,be,bv⟩
      obtain ⟨b',b'a,rfl⟩ := (e.full A b).mp ba
      exact ⟨b',b'a,(bool_entry_image Z W e).mpr be,e.mem.mp bv⟩
  refine e.mem.trans ((vr a' a'a).trans ?_)
  simp only [Br_step_d]
  exact or_congr e.mem.symm (or_congr (and_congr e.mem.symm ⟨fun h b ba be bv=>by
    obtain ⟨r,ra,re,rv⟩ := step.mpr ⟨b,ba,be,bv⟩
    exact h r ra re rv,fun h b ba be bv=>by
      obtain ⟨r,ra,re,rv⟩ := step.mp ⟨b,ba,be,bv⟩
      exact h r ra re rv⟩) (and_congr e.mem.symm step))

#print axioms bool_wf_down
#print axioms bool_sem_image
end UltimateL.HODSeat.UBScaleSource

import UltimateL_WoodinGHMartinDomainGate
import UltimateL_WoodinGHMartinFirstExit

/-! Claim 3: the unused children at a parent are a genuine final segment
of the internal naturals, not just cofinite. This uses the authors' monotone
history code; an arbitrary injection of words into the naturals would not
justify the strict safety step in the equality case. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w I e k n m s : M.Domain}

set_predicate GhMSChild / ghMSChild_m (w n m s a t) in M :=
  ⟪Fn0_d(m,w,t) ∧ s ⊆ t ∧ rd_entry0_sat_l(n,a,t)⟫

/-- The source condition on the original numbering. -/
def GhMSNumberMonotone (w e : M.Domain) : Prop :=
  ∀ n m s t a b, Fn0_d n w s → Fn0_d m w t → M.MemberSubset n m →
    (∀ i x y, M.mem i n → Rd_entry_d i x s → Rd_entry_d i y t → x=y ∨ M.mem x y) →
    Rd_entry_d s a e → Rd_entry_d t b e → a=b ∨ M.mem a b

include Z in
private theorem ms_child (hw : M.IsOmega w) (nw : M.mem n w) (mw : M.mem m w)
    (mn : M.SuccessorOf m n) (sf : Fn0_d n w s) {a : M.Domain} (aw : M.mem a w) :
    ∃ t, GhMSChild (M:=M) w n m s a t := by
  obtain ⟨f,ff,cs,na⟩ := ds_extend_l J Z hw nw (fn0_function_l K sf) aw
  obtain ⟨t,tf,ct,_⟩ := ds_prefix_l J Z hw ff mw
  exact ⟨t,fn0_of_function_l K tf,ds_prefix_mono_l J (fn0_function_l K sf) tf.1 cs ct
    (fun i hi => (mn i).mpr (.inl hi)),(ct.2 _ _).mpr ⟨mn.predecessor_mem,na⟩⟩

include Z in
private theorem ms_child_le {a b t u : M.Domain} (mn : M.SuccessorOf m n)
    (sf : Fn0_d n w s) (at' : GhMSChild (M:=M) w n m s a t) (bu : GhMSChild (M:=M) w n m s b u)
    (le : a=b ∨ M.mem a b) : ∀ i x y, M.mem i m → Rd_entry_d i x t → Rd_entry_d i y u → x=y ∨ M.mem x y := by
  intro i x y im ix iy
  rcases (mn i).mp im with h|h
  · obtain ⟨d,_,id'⟩ := sf.2.1 i h
    have dt := ((ds_restrict_iff_l J (fn0_function_l K sf) (fn0_function_l K at'.1).1).mpr at'.2.1).2 i d
    have du := ((ds_restrict_iff_l J (fn0_function_l K sf) (fn0_function_l K bu.1).1).mpr bu.2.1).2 i d
    exact .inl (((fn0_function_l K at'.1).1.2 _ _ _ ix (dt.mp id').2).trans
      ((fn0_function_l K bu.1).1.2 _ _ _ (du.mp id').2 iy))
  · obtain rfl := Z.1.eq_of_same_members i n h
    exact ((fn0_function_l K at'.1).1.2 _ _ _ at'.2.2 ix) ▸
      ((fn0_function_l K bu.1).1.2 _ _ _ bu.2.2 iy) ▸ le

include Z in
private theorem ms_child_eq {a t u : M.Domain} (hw : M.IsOmega w) (mn : M.SuccessorOf m n)
    (sf : Fn0_d n w s) (at' : GhMSChild (M:=M) w n m s a t) (au : GhMSChild (M:=M) w n m s a u) :
    t=u := by
  apply Fn0_d.ext_l Z.1 at'.1 au.1
  intro i im
  obtain ⟨x,_,ix⟩ := at'.1.2.1 i im
  obtain ⟨y,_,iy⟩ := au.1.2.1 i im
  have h := ms_child_le Z mn sf at' au (.inl rfl) i x y im ix iy
  have h' := ms_child_le Z mn sf au at' (.inl rfl) i y x im iy ix
  rcases h with eq|xy
  · exact ⟨x,ix,eq.symm ▸ iy⟩
  rcases h' with eq|yx
  · exact ⟨x,ix,eq ▸ iy⟩
  exact (KP.mem_irrefl_d K x (((hw.isOrdinal K).mem (at'.1.bound_l ix).2).transitive y yx x xy)).elim

/-- From the true child words obtain their native strictly increasing
addresses. The address of a child digit is at least the digit itself,
even in a model with nonstandard natural numbers. -/
theorem gh_martin_child_addresses (hw : M.IsOmega w) (idx : Fseq_space_d J w w I)
    (addr : M.IsSetInjectionFromTo J e I w) (mono : GhMSNumberMonotone (M:=M) w e)
    (nw : M.mem n w) (mw : M.mem m w) (mn : M.SuccessorOf m n) (sf : Fn0_d n w s) :
    ∃ f, Fn0_d w w f ∧
      (∀ a i, Rd_entry_d a i f ↔ M.mem a w ∧ ∃ t, M.mem t I ∧ GhMSChild (M:=M) w n m s a t ∧ Rd_entry_d t i e) ∧
      (∀ a b i j, M.mem a b → Rd_entry_d a i f → Rd_entry_d b j f → M.mem i j) ∧
      ∀ a i, Rd_entry_d a i f → a=i ∨ M.mem a i := by
  obtainₛ (point) f,ff,fr := ⟪a ∈ w ↦ i ∈ w | ∃ t ∈ I, GhMSChild(w,n,m,s,a,t) ∧ rd_entry0_sat_l(t,i,e)⟫ using J
  case value =>
    intro a aw
    obtain ⟨t,st⟩ := ms_child Z hw nw mw mn sf aw
    have tI := (idx t).mpr ⟨m,mw,fn0_function_l K st.1⟩
    obtain ⟨i,iw,ti⟩ := addr.1.2.2 t tI
    refine ⟨i,iw,⟨t,tI,st,ti⟩,?_⟩
    rintro j ⟨u,_,su,uj⟩
    obtain rfl := ms_child_eq Z hw mn sf st su
    exact addr.1.1.2 _ _ _ ti uj
  have rise a b i j (ab : M.mem a b) (ai : Rd_entry_d a i f) (bj : Rd_entry_d b j f) : M.mem i j := by
    obtain ⟨_,t,_,at',ti⟩ := (fr _ _).mp ai
    obtain ⟨_,u,_,bu,uj⟩ := (fr _ _).mp bj
    rcases mono m m t u i j at'.1 bu.1 (fun _ => id) (ms_child_le Z mn sf at' bu (.inr ab)) ti uj with eq|lt
    · obtain rfl := eq
      obtain rfl := addr.2 _ _ _ ti uj
      obtain rfl := (fn0_function_l K at'.1).1.2 _ _ _ at'.2.2 bu.2.2
      exact (KP.mem_irrefl_d K _ ab).elim
    · exact lt
  refine ⟨f,fn0_of_function_l K ff,fr,rise,?_⟩
  have no a i (ai : Rd_entry_d a i f) : ¬ M.mem i a := by
    intro bad
    obtainₛ Bad,br := ⟪b ∈ w | ∃ c ∈ b, rd_entry0_sat_l(b,c,f)⟫
    obtain ⟨u,ub,min⟩ := KP.mem_minimal_exists_d K ⟨a,(br a).mpr ⟨ff.input_mem_of_pairMember ai,i,bad,ai⟩⟩
    obtain ⟨_,v,vu,uv⟩ := (br u).mp ub
    have vw := ff.output_mem_of_pairMember uv
    obtain ⟨t,_,vt⟩ := ff.2.2 v vw
    exact min v ((br v).mpr ⟨vw,t,rise v u t v vu vt uv,vt⟩) vu
  intro a i ai
  exact ((hw.isOrdinal K).compare_eq_l Z.1 (ff.input_mem_of_pairMember ai)
    (ff.output_mem_of_pairMember ai)).elim Or.inl (fun h => .inr (h.resolve_right (no a i ai)))

/-- D here is the actual prefix domain of the stage, not an arbitrary
finite downset. The first digit not in D exists and the allowed children
are exactly the internal tail starting at that digit. -/
theorem gh_martin_numbered_child_tail (hw : M.IsOmega w) (idx : Fseq_space_d J w w I)
    (addr : M.IsSetInjectionFromTo J e I w) (mono : GhMSNumberMonotone (M:=M) w e)
    (nw : M.mem n w) (mw : M.mem m w) (mn : M.SuccessorOf m n) (sf : Fn0_d n w s)
    (kw : M.mem k w) {D : M.Domain} (domain : ∀ t, M.mem t D ↔ M.mem t I ∧ ∃ j, M.mem j k ∧ Rd_entry_d t j e) :
    ∃ C b, GhMartinChildAlphabet (M:=M) w D n m s C ∧ M.mem b w ∧
      ∀ a, M.mem a C ↔ M.mem a w ∧ M.MemberSubset b a := by
  obtain ⟨f,fn,read,rise,large⟩ := gh_martin_child_addresses Z hw idx addr mono nw mw mn sf
  let ff := fn0_function_l K fn
  let ow := hw.isOrdinal K
  obtainₛ C,cr := ⟪a ∈ w | ¬ ∃ t ∈ D, Fn0_d(m,w,t) ∧ s ⊆ t ∧ rd_entry0_sat_l(n,a,t)⟫
  have test {a i} (ai : Rd_entry_d a i f) : M.mem a C ↔ ¬ M.mem i k := by
    obtain ⟨aw,t,tI,at',ti⟩ := (read _ _).mp ai
    constructor
    · intro ac ik
      exact ((cr a).mp ac).2 ⟨t,(domain t).mpr ⟨tI,i,ik,ti⟩,at'⟩
    · intro bad
      refine (cr a).mpr ⟨aw,?_⟩
      rintro ⟨u,ud,au⟩
      obtain rfl := ms_child_eq Z hw mn sf at' au
      obtain ⟨_,j,jk,tj⟩ := (domain _).mp ud
      exact bad ((addr.1.1.2 _ _ _ tj ti) ▸ jk)
  obtain ⟨i,iw,ki⟩ := ff.2.2 k kw
  have kc : M.mem k C := (test ki).mpr (fun ik => (large k i ki).elim
    (fun eq => KP.mem_irrefl_d K k (eq.symm ▸ ik))
    (fun ki' => KP.mem_irrefl_d K k ((ow.mem kw).transitive i ik k ki')))
  obtain ⟨b,bc,least⟩ := KP.mem_minimal_exists_d K ⟨k,kc⟩
  have bw := ((cr b).mp bc).1
  refine ⟨C,b,cr,bw,fun a => ?_⟩
  constructor
  · intro ac
    have aw := ((cr a).mp ac).1
    refine ⟨aw,?_⟩
    rcases ow.compare_eq_l Z.1 bw aw with rfl|ba|ab
    · exact fun _ => id
    · exact (ow.mem aw).transitive.memberSubset ba
    · exact (least a ac ab).elim
  · rintro ⟨aw,ba⟩
    rcases ow.compare_eq_l Z.1 bw aw with rfl|lt|lt
    · exact bc
    · obtain ⟨i,_,bi⟩ := ff.2.2 b bw
      obtain ⟨j,_,aj⟩ := ff.2.2 a aw
      exact (test aj).mpr (fun jk => (test bi).mp bc ((ow.mem kw).transitive j jk i (rise _ _ _ _ lt bi aj)))
    · exact (KP.mem_irrefl_d K a (ba a lt)).elim

#print axioms gh_martin_child_addresses
#print axioms gh_martin_numbered_child_tail
end UltimateL.Intro.RankMarker

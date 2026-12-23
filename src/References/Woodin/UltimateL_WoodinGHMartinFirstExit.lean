import UltimateL_WoodinGHMartinSafeChildren
import YesMetaZFC.SetTheory.Card.FiniteOrdinal
import YesMetaZFC.SetTheory.Card.FiniteImage
import YesMetaZFC.SetTheory.Descriptive.Coding.Prefix

/-! First-exit routing at an actual model-finite neighbourhood of words.
The carrier D, its words, digits, and least exit time are sets of M. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
open UltimateL.Sealing UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {w D x : M.Domain} (hw : M.IsOmega w) (fin : Finite_d J w D)
    (words : ∀ s, M.mem s D → ∃ n, M.mem n w ∧ Fn0_d n w s)

/- An actual finite set of words has uniformly bounded internal lengths. -/
include hw fin words in
private theorem gh_neighbourhood_height :
    ∃ t, M.mem t w ∧ ∀ s n, M.mem s D → Fn0_d n w s → M.mem n t := by
  obtainₛ A,ar,G,gf,gr := ⟪s ∈ D ↦ n | n ∈ w ∧ Fn0_d(n,w,s)⟫ using J
  case unique => exact fun _ _ _ _ a b => a.2.domain_eq_l Z.1 b.2
  have fa := ZF.finite_image_l J Z hw fin gf (fun n na => by
    obtain ⟨s,sd,h⟩ := (ar n).mp na
    exact ⟨s,sd,(gr s n).mpr ⟨sd,h⟩⟩)
  obtain ⟨t,tw,bt⟩ := ZF.finite_nat_bound_l J Z hw fa (fun n na => ((ar n).mp na).elim fun _ h => h.2.1)
  refine ⟨t,tw,?_⟩
  intro s n sd sn
  obtain ⟨m,mw,sm⟩ := words s sd
  exact bt n ((ar n).mpr ⟨s,sd,(sm.domain_eq_l Z.1 sn) ▸ mw,sn⟩)

/-- Parent, first missing child, and digit of the input real; all earlier
prefixes belong to D. The empty word is explicitly required in D. -/
structure GhMartinFirstExit (w D x k t s c a : M.Domain) : Prop where
  kw : M.mem k w
  tw : M.mem t w
  successor : M.SuccessorOf t k
  previous : Fn0_d k w s
  previous_prefix : M.MemberSubset s x
  previous_fixed : M.mem s D
  child : Fn0_d t w c
  child_prefix : M.MemberSubset c x
  child_missing : ¬ M.mem c D
  digit : Rd_entry_d k a c
  earlier : ∀ j v, M.mem j t → Fn0_d j w v → M.MemberSubset v x → M.mem v D

include hw fin words in
theorem gh_martin_first_exit (root : ∀ o s, (∀ b, ¬ M.mem b o) → Fn0_d o w s → M.mem s D)
    (xf : Fn0_d w w x) :
    ∃ k t s c a, GhMartinFirstExit (M := M) w D x k t s c a := by
  have ff := fn0_function_l K xf
  obtain ⟨b,bw,hb⟩ := gh_neighbourhood_height Z hw fin words
  obtain ⟨v,vf,vc,_⟩ := ds_prefix_l J Z hw ff bw
  have vs := (ds_restrict_iff_l J vf ff.1).mp vc
  have vn := fn0_of_function_l K vf
  obtainₛ B,br := ⟪t ∈ w | ∃ c, Fn0_d(t,w,c) ∧ c ⊆ x ∧ ¬ c ∈ D⟫
  obtain ⟨t,tb,minimal⟩ := KP.mem_minimal_exists_d K ⟨b,(br b).mpr
    ⟨bw,v,vn,vs,fun vd => KP.mem_irrefl_d K b (hb v b vd vn)⟩⟩
  obtain ⟨tw,c,cf,cx,miss⟩ := (br t).mp tb
  have early (j v) (jt : M.mem j t) (vf : Fn0_d j w v) (vx : M.MemberSubset v x) : M.mem v D :=
    Classical.byContradiction fun no => minimal j ((br j).mpr ⟨hw.transitive K t tw j jt,v,vf,vx,no⟩) jt
  have nz : ∃ i, M.mem i t := Classical.byContradiction fun no =>
    miss (root t c (fun i it => no ⟨i,it⟩) cf)
  obtain ⟨k,kw,tk⟩ := hw.exists_predecessor_of_mem_of_nonempty Z tw nz
  obtain ⟨s,sf,sc,_⟩ := ds_prefix_l J Z hw ff kw
  have sx := (ds_restrict_iff_l J sf ff.1).mp sc
  have sn := fn0_of_function_l K sf
  obtain ⟨a,_,ka⟩ := (fn0_function_l K cf).2.2 k tk.predecessor_mem
  exact ⟨k,t,s,c,a,kw,tw,tk,sn,sx,early k s tk.predecessor_mem sn sx,cf,cx,miss,ka,early⟩

/-- Available digits are *all and only* those for which the child of the
given parent does not occur in D. -/
set_predicate GhMartinChildAlphabet / ghMartinChildAlphabet_m (w D k t s C) in M :=
  ⟪∀ a, a ∈ C ↔ a ∈ w ∧ ¬ ∃ c ∈ D,
    Fn0_d(t,w,c) ∧ s ⊆ c ∧ rd_entry0_sat_l(k,a,c)⟫

include hw fin words in
private theorem gh_neighbourhood_digits (k : M.Domain) :
    ∃ b, M.mem b w ∧ ∀ s a, M.mem s D → Rd_entry_d k a s → M.mem a b := by
  obtainₛ S,sr := ⟪s ∈ D | ∃ a, rd_entry0_sat_l(k,a,s)⟫
  obtainₛ A,ar,F,ff,fr := ⟪s ∈ S ↦ a | rd_entry0_sat_l(k,a,s)⟫ using J
  case unique =>
    intro s ss a b ka kb
    obtain ⟨_,_,sf⟩ := words s ((sr s).mp ss).1
    exact (fn0_function_l K sf).1.2 k a b ka kb
  have fs := ZF.finite_subset_l J Z fin (fun s ss => ((sr s).mp ss).1)
  have fa := ZF.finite_image_l J Z hw fs ff (fun a h => by
    obtain ⟨s,ss,ka⟩ := (ar a).mp h
    exact ⟨s,ss,(fr s a).mpr ⟨ss,ka⟩⟩)
  have sub : M.MemberSubset A w := by
    intro a ha
    obtain ⟨s,ss,ka⟩ := (ar a).mp ha
    obtain ⟨_,_,sf⟩ := words s ((sr s).mp ss).1
    exact (sf.bound_l ka).2
  obtain ⟨b,bw,bt⟩ := ZF.finite_nat_bound_l J Z hw fa sub
  exact ⟨b,bw,fun s a sd ka => bt a ((ar a).mpr ⟨s,(sr s).mpr ⟨sd,a,ka⟩,ka⟩)⟩

include hw fin words in
theorem gh_martin_split_at_node (k t s : M.Domain) :
    ∃ C L H, GhMartinChildAlphabet (M := M) w D k t s C ∧ GhMartinSafeSplit Z C L H := by
  obtainₛ C,cr := ⟪a ∈ w | ¬ ∃ c ∈ D, Fn0_d(t,w,c) ∧ s ⊆ c ∧ rd_entry0_sat_l(k,a,c)⟫
  obtain ⟨b,bw,bd⟩ := gh_neighbourhood_digits Z hw fin words k
  have cof (i) (iw : M.mem i w) : ∃ j, M.mem j C ∧ M.mem i j := by
    rcases KP.ordinal_trichotomy_l K ((hw.isOrdinal K).mem iw) ((hw.isOrdinal K).mem bw) with eq|ib|bi
    · subst i
      obtain ⟨j,q,jw⟩ := hw.1.2 b bw
      exact ⟨j,(cr j).mpr ⟨jw,fun ⟨c,cd,_,_,d⟩ => KP.mem_irrefl_d K j
        (((hw.isOrdinal K).mem jw).transitive b q.predecessor_mem j (bd c j cd d))⟩,q.predecessor_mem⟩
    · exact ⟨b,(cr b).mpr ⟨bw,fun ⟨c,cd,_,_,d⟩ => KP.mem_irrefl_d K b (bd c b cd d)⟩,ib⟩
    · obtain ⟨j,q,jw⟩ := hw.1.2 i iw
      exact ⟨j,(cr j).mpr ⟨jw,fun ⟨c,cd,_,_,d⟩ => KP.mem_irrefl_d K j
        (((hw.isOrdinal K).mem jw).transitive b ((q b).mpr (.inl bi)) j (bd c j cd d))⟩,q.predecessor_mem⟩
  obtain ⟨L,H,split⟩ := gh_martin_safe_children Z hw (fun a ac => ((cr a).mp ac).1) cof
  exact ⟨C,L,H,cr,split⟩

/- Two words with the same parent, length, and new digit coincide. -/
include Z in
private theorem gh_martin_child_unique {w k t s c d a : M.Domain} (tk : M.SuccessorOf t k)
    (sf : Fn0_d k w s) (cf : Fn0_d t w c) (df : Fn0_d t w d)
    (sc : M.MemberSubset s c) (sd : M.MemberSubset s d)
    (ca : Rd_entry_d k a c) (da : Rd_entry_d k a d) : c = d := by
  have fs := fn0_function_l K sf
  have fc := fn0_function_l K cf
  have fd := fn0_function_l K df
  have pc := (ds_restrict_iff_l J fs fc.1).mpr sc
  have pd := (ds_restrict_iff_l J fs fd.1).mpr sd
  apply fc.1.1.eq_of_pairMember_iff Z.1 fd.1.1
  intro i v
  have take {c d} (cf : Fn0_d t w c)
      (pc : M.IsRestrictionOf J s c k) (pd : M.IsRestrictionOf J s d k)
      (ca : Rd_entry_d k a c) (da : Rd_entry_d k a d) (e : Rd_entry_d i v c) : Rd_entry_d i v d := by
    rcases (tk i).mp (cf.bound_l e).1 with ik|eq
    · exact ((pd.2 i v).mp ((pc.2 i v).mpr ⟨ik,e⟩)).2
    · obtain rfl := Z.1.eq_of_same_members i k eq
      exact ((fn0_function_l K cf).1.2 i a v ca e) ▸ da
  exact ⟨take cf pc pd ca da,take df pd pc da ca⟩

/- At the actual least exit the actual new digit belongs to the exact child alphabet. -/
include Z in
theorem GhMartinFirstExit.allowed {w D x k t s c a C : M.Domain}
    (ex : GhMartinFirstExit (M := M) w D x k t s c a) (xf : Fn0_d w w x)
    (al : GhMartinChildAlphabet (M := M) w D k t s C) : M.mem a C := by
  have fs := fn0_function_l K ex.previous
  have fc := fn0_function_l K ex.child
  have fx := fn0_function_l K xf
  have sc := ds_prefix_mono_l J fs fc.1 ((ds_restrict_iff_l J fs fx.1).mpr ex.previous_prefix)
    ((ds_restrict_iff_l J fc fx.1).mpr ex.child_prefix) (fun i hi => (ex.successor i).mpr (.inl hi))
  refine (al a).mpr ⟨(ex.child.bound_l ex.digit).2,?_⟩
  rintro ⟨d,dd,df,sd,da⟩
  exact ex.child_missing ((gh_martin_child_unique Z ex.successor ex.previous ex.child df sc sd ex.digit da).symm ▸ dd)

/- Rerouting changes just the first unfixed coordinate. All earlier word tests,
the same parent, and the same first exit time persist on the new real. -/
include Z hw in
theorem GhMartinFirstExit.reroute {k t s c a C d : M.Domain}
    (ex : GhMartinFirstExit (M := M) w D x k t s c a) (xf : Fn0_d w w x)
    (al : GhMartinChildAlphabet (M := M) w D k t s C) (dC : M.mem d C) :
    ∃ y v, Fn0_d w w y ∧ GhMartinFirstExit (M := M) w D y k t s v d ∧
      ∀ i b, Rd_entry_d i b y ↔ M.mem i w ∧
        ((i = k ∧ b = d) ∨ (i ≠ k ∧ Rd_entry_d i b x)) := by
  obtainₛ (point) y,fy,yr := ⟪i ∈ w ↦ b ∈ w |
    ((i = k) ∧ (b = d)) ∨
    (¬ (i = k) ∧ rd_entry0_sat_l(i,b,x))⟫ using J
  case value =>
    intro i iw
    by_cases eq : i = k
    · exact ⟨d,((al d).mp dC).1,.inl ⟨eq,rfl⟩,fun _ h => ((h.resolve_right (fun h => h.1 eq)).2).symm⟩
    · obtain ⟨b,bw,e⟩ := xf.2.1 i iw
      exact ⟨b,bw,.inr ⟨eq,e⟩,fun b' h => (fn0_function_l K xf).1.2 i b b' e
        ((h.resolve_left (fun h => eq h.1)).2)⟩
  have fx := fn0_function_l K xf
  have yn := fn0_of_function_l K fy
  have same (i b) (ik : M.mem i k) : Rd_entry_d i b x ↔ Rd_entry_d i b y := by
    have iw := hw.transitive K k ex.kw i ik
    have ne : i ≠ k := fun e => KP.mem_irrefl_d K k (e ▸ ik)
    exact ⟨fun e => (yr i b).mpr ⟨iw,.inr ⟨ne,e⟩⟩,
      fun e => ((((yr i b).mp e).2).resolve_left (fun h => ne h.1)).2⟩
  have sx := (ds_restrict_iff_l J (fn0_function_l K ex.previous) fx.1).mpr ex.previous_prefix
  have sy : M.IsRestrictionOf J s y k := ⟨sx.1,fun i b => (sx.2 i b).trans
    (and_congr_right fun ik => same i b ik)⟩
  have sy' := (ds_restrict_iff_l J (fn0_function_l K ex.previous) fy.1).mp sy
  obtain ⟨v,fv,vy,_⟩ := ds_prefix_l J Z hw fy ex.tw
  have vn := fn0_of_function_l K fv
  have dv := (vy.2 k d).mpr ⟨ex.successor.predecessor_mem,(yr k d).mpr ⟨ex.kw,.inl ⟨rfl,rfl⟩⟩⟩
  have sv := ds_prefix_mono_l J (fn0_function_l K ex.previous) fv.1 sy vy
    (fun i hi => (ex.successor i).mpr (.inl hi))
  refine ⟨y,v,yn,⟨ex.kw,ex.tw,ex.successor,ex.previous,sy',ex.previous_fixed,vn,
    (ds_restrict_iff_l J fv fy.1).mp vy,fun vd => ((al d).mp dC).2 ⟨v,vd,vn,sv,dv⟩,dv,?_⟩,yr⟩
  intro j p jt pf py
  have jp : M.MemberSubset j k := by
    rcases (ex.successor j).mp jt with jk|eq
    · exact ((hw.isOrdinal K).mem ex.kw).transitive j jk
    · exact fun i h => (eq i).mp h
  have r := (ds_restrict_iff_l J (fn0_function_l K pf) fy.1).mpr py
  have px : M.IsRestrictionOf J p x j := ⟨r.1,fun i b => (r.2 i b).trans
    (and_congr_right fun ij => (same i b (jp i ij)).symm)⟩
  exact ex.earlier j p jt pf ((ds_restrict_iff_l J (fn0_function_l K pf) fx.1).mp px)

#print axioms GhMartinFirstExit.allowed
#print axioms GhMartinFirstExit.reroute

#print axioms gh_martin_first_exit
#print axioms gh_martin_split_at_node
end UltimateL.Intro.RankMarker

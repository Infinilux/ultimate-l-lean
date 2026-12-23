import UltimateL_WoodinGHSteelTrangOldCoincidence
import UltimateL_WoodinGHPrincipalTheta
import UltimateL_WoodinGHFirstOmission

/-! A sharp criterion at the actual Wadge-minimal principal parameter, not
just a bound at unions below the first failure.  In particular the
pointclass generating the old model is a *set of sets*, not a real set. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ x f g I G T A S D U α δ : M.Domain}

private theorem old_read (gap : GhIndexedGap Z w R θ I x f g) (old : Seed (M:=M) G R T) :
    GhInternalMarkedWitness Z old x f g ↔
      ∃ E, La_d T E ∧ M.MemberSubset E R ∧ GhFixedGoal (M:=M) x f g E R := by
  let L := relativeModel Z T
  let j := la_inner_l Z old.transitive
  let e : FullMap L M := ⟨Subtype.val,j.inj,j.full⟩
  let r := old.real Z
  constructor
  · rintro ⟨y,i,k,E,hy,hi,hk,sub,h⟩
    let args : Fin 3 → L.Domain := fun t => [y,i,k].get t
    have vs : e.map ∘ args = (fun t => [x,f,g].get t) := funext
      (Fin.cases hy (Fin.cases hi (Fin.cases hk (fun t => t.elim0))))
    have read := rt_truth_of_full_real_set e (A:=E) (R:=r) (ghTraceReal decode decode_closed) args
    rw [vs] at read
    exact ⟨E.val,E.property,(image_subset_iff_l e.map e.inj e.full).mpr sub,read.mp h⟩
  rintro ⟨C,ct,cr,ok⟩
  let E : L.Domain := ⟨C,ct⟩
  obtain ⟨y,_,hy⟩ := (e.full r x).mp gap.xr
  obtain ⟨i,_,hi⟩ := (e.full r f).mp ((gap.real.2 f).mpr (fn0_function_l K gap.idx.fst))
  obtain ⟨k,_,hk⟩ := (e.full r g).mp ((gap.real.2 g).mpr (fn0_function_l K gap.idx.snd))
  let args : Fin 3 → L.Domain := fun t => [y,i,k].get t
  have vs : e.map ∘ args = (fun t => [x,f,g].get t) := funext
    (Fin.cases hy (Fin.cases hi (Fin.cases hk (fun t => t.elim0))))
  have read := rt_truth_of_full_real_set e (A:=E) (R:=r) (ghTraceReal decode decode_closed) args
  rw [vs] at read
  exact ⟨y,i,k,E,hy,hi,hk,fun a h => cr a.val h,read.mpr ok⟩

/-- The fixed witness descends iff the canonical principal parameter belongs
to the old model. In the reverse direction that parameter need not itself
be SCS, or a successful test code. -/
theorem gh_old_marked_iff_principal_mem (gap : GhIndexedGap Z w R θ I x f g)
    (point : GhPrincipalPoint Z R θ I x A S) (old : Seed (M:=M) G R T) :
    GhInternalMarkedWitness Z old x f g ↔ La_d T A := by
  rw [old_read Z gap old]
  constructor
  · rintro ⟨C,ct,cr,ok⟩
    obtain ⟨V,v⟩ := seed_exists Z C R
    have root := gh_actual_named_original_root Z gap.real gap.dc gap.theta cr v gap.xr gap.idx
      cr (v.contains_left Z) decode decode_closed ok
    obtain ⟨red,mem,_⟩ := point.2.2.2 C V cr v
    exact gh_real_seed_monotone_param Z old ct v (mem.mp (red.mp root))
  intro at'
  have self := (point.2.2.2 A S point.1 point.2.1).1.mp point.2.2.1
  obtain ⟨C,cr,cs,yes,_⟩ := gh_point_forces_nonpresented_in_seed Z gap point point.1 point.2.1 self
  exact ⟨C,gh_real_seed_monotone_param Z old at' point.2.1 cs,cr,yes⟩

/-- Separation in L(D,R) reconstructs the entire original SCS pointclass
as the strict Wadge predecessors of the first unpresented degree. In
contrast to reflection of a single represented set, this works even if
the first omitted degree itself does not belong to the old model. -/
theorem gh_scs_pointclass_in_first_omission (gap : GhIndexedGap Z w R θ I x f g)
    (scs : ∀ B, M.mem B G ↔ GhTwoSuslin Z w R B)
    (ds : M.MemberSubset D R) (t : Seed (M:=M) D R U)
    (cut : ∀ b, M.MemberSubset b R →
      (GhPresented Z w R θ b ↔ ¬ GhSignedReducible Z R I D b)) : La_d U G := by
  let L := relativeModel Z U
  let W := la_model_zf_l U Z t.transitive
  let j := la_inner_l Z t.transitive
  let e : FullMap L M := ⟨Subtype.val,j.inj,j.full⟩
  let r := t.real Z
  let d : L.Domain := ⟨D,t.contains_left Z⟩
  obtain ⟨v,rv⟩ := Wadge.reflect_reals Z W j (r:=r) gap.real
  have ew : e.map v = w := KP.kp_omega_image_eq_l (ZF.modelsKP W) K e.map e.inj e.full rv.1 gap.real.1
  have big : Baire_d J (e.map v) (e.map r) := ew.symm ▸ gap.real
  have red (b c : L.Domain) : WadgeRed (D:=L) v r b c ↔ Reduces (M:=M) w R b.val c.val := by
    change Reduces (M:=L) v r b c ↔ _
    rw [← ew]
    exact reduces_iff_same_reals Z W e rv big
  have law {Y} (yr : M.MemberSubset Y R) :
      M.mem Y G ↔ WadgeStrict (D:=M) w R Y D := by
    refine (scs Y).trans ?_
    constructor
    · intro h
      exact gh_wadge_strict_of_not_reverse Z gap.real gap.finite
        (unary_wadge_semilinearity_of_ad Z gap.real gap.ad) yr ds
        ((cut Y yr).mp (gh_martin_two_suslin Z gap.real gap.ad gap.dc gap.theta h).1)
    intro lt
    exact gh_two_suslin_of_presented Z gap.real gap.ad gap.dc gap.theta
      ((cut Y yr).mpr (gh_not_reverse_of_wadge_strict Z gap.real gap.finite ds lt))
  obtain ⟨P,pow⟩ := ZF.exists_powerSet W r
  obtainₛ C,read := ⟪b ∈ P | WadgeStrict(v,r,b,d)⟫
  have eq : C.val = G := by
    apply Z.1.eq_of_same_members
    intro B
    constructor
    · intro bc
      obtain ⟨b,bb,rfl⟩ := (j.full C B).mp bc
      obtain ⟨bp,lo,hi⟩ := (read b).mp bb
      have br := (image_subset_iff_l e.map e.inj e.full).mpr ((pow b).mp bp)
      exact (law br).mpr ⟨(red b d).mp lo,fun t => hi ((red d b).mpr t)⟩
    intro bg
    have br := ((scs B).mp bg).1
    obtain ⟨lo,hi⟩ := (law br).mp bg
    obtain ⟨b,bs,eqb⟩ := range_of_reduces_to_represented Z W e rv big br (B:=d) (ew.symm ▸ lo)
    subst B
    exact e.mem.mpr ((read b).mpr ⟨(pow b).mpr bs,(red b d).mpr lo,fun t => hi ((red d b).mp t)⟩)
  exact eq ▸ C.property

/-- Either every real set of O is already ambient SCS, or O is precisely
the single-real-set model generated by the least omitted Wadge degree.
Nothing here asserts that every element of a derived model is SCS. -/
theorem gh_old_scs_or_first_omission_model (gap : GhIndexedGap Z w R θ I x f g)
    (scs : ∀ B, M.mem B G ↔ GhTwoSuslin Z w R B) (old : Seed (M:=M) G R T)
    (ds : M.MemberSubset D R) (seed : Seed (M:=M) D R U)
    (cut : ∀ b, M.MemberSubset b R →
      (GhPresented Z w R θ b ↔ ¬ GhSignedReducible Z R I D b)) :
    (∀ b, M.MemberSubset b R → La_d T b → GhTwoSuslin Z w R b) ∨
      (∀ z, La_d T z ↔ La_d U z) := by
  by_cases h : ∀ b, M.MemberSubset b R → La_d T b → GhTwoSuslin Z w R b
  · exact .inl h
  obtain ⟨b,br,bt,miss⟩ : ∃ b, M.MemberSubset b R ∧ La_d T b ∧ ¬ GhTwoSuslin Z w R b :=
    Classical.byContradiction fun no => h (fun b br bt => Classical.byContradiction
      fun miss => no ⟨b,br,bt,miss⟩)
  have red : GhSignedReducible Z R I D b := Classical.byContradiction fun no =>
    miss (gh_two_suslin_of_presented Z gap.real gap.ad gap.dc gap.theta ((cut b br).mpr no))
  obtain ⟨Y,t⟩ := seed_exists Z b R
  have dt : La_d T D := gh_real_seed_monotone_param Z old bt t
    (gh_real_set_in_seed_of_signed Z gap.real gap.finite t ds red)
  have gu := gh_scs_pointclass_in_first_omission Z gap scs ds seed cut
  exact .inr fun z => ⟨gh_real_seed_monotone_param Z seed gu old (z:=z),
    gh_real_seed_monotone_param Z old dt seed (z:=z)⟩


/-- Under the actual indexed gap the old pointclass itself, not just each
of its elements, belongs to the least principal model: this model has a
successful nonpresented code C, hence contains the first omission and can
recover the entire old pointclass by Wadge separation. -/
theorem gh_principal_contains_old_pointclass (gap : GhIndexedGap Z w R θ I x f g)
    (scs : ∀ B, M.mem B G ↔ GhTwoSuslin Z w R B)
    (point : GhPrincipalPoint Z R θ I x A S) : La_d S G := by
  have self := (point.2.2.2 A S point.1 point.2.1).1.mp point.2.2.1
  obtain ⟨C,cr,cs,_,np⟩ := gh_point_forces_nonpresented_in_seed Z gap point point.1 point.2.1 self
  obtain ⟨D,ds,_,cut⟩ := gh_first_omission Z gap.real gap.ad gap.dc gap.theta gap.finite
    gap.minimum cr np
  obtain ⟨U,seed⟩ := seed_exists Z D R
  obtain ⟨V,v⟩ := seed_exists Z C R
  have cd : GhSignedReducible Z R I D C := Classical.byContradiction fun no => np ((cut C cr).mpr no)
  have sd := gh_real_seed_monotone_param Z point.2.1 cs v
    (gh_real_set_in_seed_of_signed Z gap.real gap.finite v ds cd)
  exact gh_real_seed_monotone_param Z point.2.1 sd seed
    (gh_scs_pointclass_in_first_omission Z gap scs ds seed cut)

private theorem old_theta_obstructs_absence (gap : GhIndexedGap Z w R θ I x f g)
    (old : Seed (M:=M) G R T) (s : Seed (M:=M) A R S) (ar : M.MemberSubset A R)
    (hg : ThetaAt Z old δ) (ha : ThetaAt Z s α) (gs : La_d S G) (miss : ¬ La_d T A)
    (le : M.MemberSubset α δ) : False := by
  obtain ⟨b,valid,cover⟩ := cover_of_alternative Z old s gap.real gap.finite ar
    (fun q _ => alternative_of_ad Z gap.real gap.finite gap.ad A q) miss
  obtain ⟨j,eq⟩ := common_map Z old s gs
  obtain ⟨d,rfl,hd⟩ := hg
  obtain ⟨k,rfl,hk⟩ := ha
  refine diagonal (la_model_zf_l S Z s.transitive) valid (inhabited Z old s ar miss) hk ?_
  intro o ok nz
  have od : (relativeModel Z S).mem o (j.map d) := by
    change M.mem o.val (j.map d).val
    rw [eq]
    exact le _ ok
  obtain ⟨i,id,rfl⟩ := (j.full d o).mp od
  obtain ⟨z,hz⟩ := nz
  obtain ⟨y,hy,_⟩ := (j.full i z).mp hz
  obtain ⟨f,fn,onto⟩ := onto_below (la_model_zf_l T Z old.transitive) hd id ⟨y,hy⟩
  exact cover.presents Z old s j eq (hd.1.mem id) fn onto

/-- A concrete ordinal alternative for the *actual* new-to-old comparison:
the original fixed test has an old witness iff the Theta of the
Wadge-minimal principal parameter's seed is no larger than old Theta.
The proof recovers the entire SCS set on the omitted side and applies the
same-real Wadge-cover diagonal to prewellorders of the old model. -/
theorem gh_old_marked_iff_principal_theta (gap : GhIndexedGap Z w R θ I x f g)
    (scs : ∀ B, M.mem B G ↔ GhTwoSuslin Z w R B) (old : Seed (M:=M) G R T)
    (point : GhPrincipalPoint Z R θ I x A S)
    (hg : ThetaAt Z old δ) (ha : ThetaAt Z point.2.1 α) :
    GhInternalMarkedWitness Z old x f g ↔ M.MemberSubset α δ := by
  rw [gh_old_marked_iff_principal_mem Z gap point old]
  refine ⟨fun at' => theta_mono Z old point.2.1 hg ha at',?_⟩
  intro le
  apply Classical.byContradiction
  intro miss
  have gs := gh_principal_contains_old_pointclass Z gap scs point
  exact old_theta_obstructs_absence Z gap old point.2.1 point.1 hg ha gs miss le

/-- No least-degree support, old model, or Theta values are supplied as
assumptions: all are constructed from the native indexed gap. -/
theorem gh_indexed_old_theta_cut (gap : GhIndexedGap Z w R θ I x f g) :
    ∃ G T, ∃ old : Seed (M:=M) G R T, (∀ B, M.mem B G ↔ GhTwoSuslin Z w R B) ∧
      ∃ A S, ∃ point : GhPrincipalPoint Z R θ I x A S, ∃ α δ,
        ThetaAt Z point.2.1 α ∧ ThetaAt Z old δ ∧
        (∀ z, La_d T z → La_d S z) ∧ M.MemberSubset δ α ∧
        (GhInternalMarkedWitness Z old x f g ↔ α = δ) ∧
        (¬ GhInternalMarkedWitness Z old x f g ↔ M.mem δ α) := by
  obtain ⟨G,scs⟩ := gh_old_scs_pointclass Z gap.real gap.ad gap.dc gap.theta
  obtain ⟨T,old⟩ := seed_exists Z G R
  obtain ⟨B,Y,br,seed,full⟩ := gap.generator
  obtain ⟨A,S,point⟩ := gh_principal_point_of_od Z gap.real gap.dc gap.theta br seed full
    gap.finite gap.minimum gap.xr gap.od
  obtain ⟨a,ha⟩ := theta_exists (la_model_zf_l S Z point.2.1.transitive) (point.2.1.real Z)
  obtain ⟨d,hd⟩ := theta_exists (la_model_zf_l T Z old.transitive) (old.real Z)
  have pa : ThetaAt Z point.2.1 a.val := ⟨a,rfl,ha⟩
  have od : ThetaAt Z old d.val := ⟨d,rfl,hd⟩
  have eq := gh_old_marked_iff_principal_theta Z gap scs old point od pa
  have oa := gh_seed_theta_ordinal Z point.2.1 pa
  have og := gh_seed_theta_ordinal Z old od
  have gs := gh_principal_contains_old_pointclass Z gap scs point
  have lower := theta_mono Z point.2.1 old pa od gs
  have same : GhInternalMarkedWitness Z old x f g ↔ a.val = d.val :=
    ⟨fun h => Z.1.eq_of_same_members _ _ (fun z => ⟨(eq.mp h) z,lower z⟩),
      fun e => eq.mpr (e ▸ fun _ => id)⟩
  refine ⟨G,T,old,scs,A,S,point,a.val,d.val,pa,od,
    (fun _ => gh_real_seed_monotone_param Z point.2.1 gs old),lower,same,?_⟩
  constructor
  · intro miss
    rcases KP.ordinal_trichotomy_l K oa og with h | h | h
    · exact (miss (eq.mpr (h ▸ fun _ => id))).elim
    · exact (miss (eq.mpr (og.transitive.memberSubset h))).elim
    exact h
  exact fun h yes => KP.mem_irrefl_d K d.val ((eq.mp yes) _ h)

#print axioms gh_old_marked_iff_principal_mem
#print axioms gh_scs_pointclass_in_first_omission
#print axioms gh_old_scs_or_first_omission_model
#print axioms gh_principal_contains_old_pointclass
#print axioms gh_old_marked_iff_principal_theta
#print axioms gh_indexed_old_theta_cut
end UltimateL.Intro.RankMarker

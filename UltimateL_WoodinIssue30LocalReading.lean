import UltimateL_WoodinIssue30CofinalPair

/-!
# Issue 30: the assembled pair reads the original local signs

A forcing assertion of complementarity alone does not mention the
intended set of *new* reals. Compare two ground descriptions there
by the absolute rank of each mixed-sign product. No identification
of the witness produced by first-order transfer is needed.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Sealing.Measure
universe u v
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {N : Structure.{v}} (W : N.Models ZF) (j : FullMap M N)
local_alias "J" => kp_pair_l (ZF.modelsKP W)
local_alias "i" => j.map
variable {w R A H Y F T S H' Y' F' T' S' : M.Domain} {x : N.Domain}

/-- A point needs a single local branch, of the intended sign.
The local tree is required only to be sound on ground points. It
need not coincide with any summand or cover another new real.
The global pair is required to cover only the point in question. -/
theorem issue30_read_signed_point
    (pair : GroundPair Z w R A H Y F T S)
    (atPoint : Tp_projection_d J (i w) (i w) (i Y) (i F) (i T) x ↔
      ¬ Tp_projection_d J (i w) (i w) (i Y) (i F) (i S) x)
    (letters : M.IsCartesianProduct I Y' w H')
    (words : Fseq_space_d I w Y' F') (tree : Tree_d F' T')
    (truth : Prop)
    (sound : ∀ y, Fn0_d w w y → Tp_projection_d I w w Y' F' T' y →
      (M.mem y A ↔ truth))
    (branch : Tp_projection_d J (i w) (i w) (i Y') (i F') (i T') x) :
    Tp_projection_d J (i w) (i w) (i Y) (i F) (i T) x ↔ truth := by
  obtain ⟨real,p,f,t,s,agree⟩ := pair
  have hw := real.1
  have wn := image_omega_kp_l j.map j.inj j.full Z (ZF.modelsKP W) hw
  have dc := ZFC.dc_l I C hw
  constructor
  · intro hit
    apply Classical.byContradiction
    intro no
    refine tp_disjoint_image_l Z W j.map j.inj j.full hw wn dc p letters f words t tree
      ?_ x hit branch
    intro y old loc
    have fy := old.elim (fun _ h => fn0_of_function_l (ZF.modelsKP Z) h.2.2.1)
    exact no ((sound y fy loc).mp ((agree y fy).1.mp old))
  · intro yes
    apply atPoint.mpr
    intro hit
    refine tp_disjoint_image_l Z W j.map j.inj j.full hw wn dc p letters f words s tree
      ?_ x hit branch
    intro y old loc
    have fy := old.elim (fun _ h => fn0_of_function_l (ZF.modelsKP Z) h.2.2.1)
    exact (agree y fy).2.mp old ((sound y fy loc).mpr yes)

/-- The local pair may depend on x and can use an unrelated alphabet.
Only a local cover, not a local complement at x, is required. -/
theorem issue30_local_global_agree
    (pair : GroundPair Z w R A H Y F T S)
    (loc : GroundPair Z w R A H' Y' F' T' S')
    (atPoint : Tp_projection_d J (i w) (i w) (i Y) (i F) (i T) x ↔
      ¬ Tp_projection_d J (i w) (i w) (i Y) (i F) (i S) x)
    (covered : Tp_projection_d J (i w) (i w) (i Y') (i F') (i T') x ∨
      Tp_projection_d J (i w) (i w) (i Y') (i F') (i S') x) :
    (Tp_projection_d J (i w) (i w) (i Y) (i F) (i T) x ↔
      Tp_projection_d J (i w) (i w) (i Y') (i F') (i T') x) ∧
    (Tp_projection_d J (i w) (i w) (i Y) (i F) (i S) x ↔
      Tp_projection_d J (i w) (i w) (i Y') (i F') (i S') x) := by
  obtain ⟨_,letters,words,t,s,signs⟩ := loc
  have pos (q : Tp_projection_d J (i w) (i w) (i Y') (i F') (i T') x) :=
    (issue30_read_signed_point C W j pair atPoint letters words t True
      (fun y fy h => iff_true_intro ((signs y fy).1.mp h)) q).mpr trivial
  have neg (q : Tp_projection_d J (i w) (i w) (i Y') (i F') (i S') x) :=
    (issue30_read_signed_point C W j pair atPoint letters words s False
      (fun y fy h => iff_false_intro ((signs y fy).2.mp h)) q).mp
  exact ⟨⟨fun h => covered.resolve_right (fun n => neg n h),pos⟩,
    ⟨fun h => covered.resolve_left (fun p => atPoint.mp (pos p) h),
      fun n => Classical.byContradiction (fun no => neg n (atPoint.mpr no))⟩⟩

/-- A cofinal supply of strictly bounded pairs, as in the local
tree-production statement. No cofinal enumeration is supplied. -/
theorem issue30_cofinal_strict_pair {δ : M.Domain}
    (ord : M.IsOrdinal δ) (wd : M.mem w δ)
    (localAt : ∀ k, M.mem k δ → ∃ γ, M.IsCardinal I γ ∧ M.mem k γ ∧
      ∃ L Q K V U, GroundPair Z w R A L Q K V U ∧
        ∀ P D, M.CardinalLess I P γ → Cond_order_d M P D P →
          Cr_force_cover_d (M:=M) P D w Q K V U) :
    ∃ Ω Q K V U, M.IsOrdinal Ω ∧ GroundPair Z w R A Ω Q K V U ∧
      ∀ P D, M.CardinalLess I P δ → Cond_order_d M P D P →
        QComplements (M:=M) P D w Q K V U := by
  apply issue30_cofinal_small_complement C ord wd
  intro k hk
  obtain ⟨γ,card,lt,L,Q,K,V,U,pair,cov⟩ := localAt k hk
  refine ⟨L,Q,K,V,U,pair,?_⟩
  rintro P D ⟨f,fi⟩ order
  refine cov P D ?_ order
  obtain ⟨_,inc⟩ := ZF.exists_inclusionInjection Z I (card.1.transitive.memberSubset lt)
  refine ⟨ZF.exists_compositionInjection Z I fi inc,?_⟩
  intro eq
  obtain ⟨_,gi⟩ := eq.symm Z I
  exact ZF.cardinal_not_le_member_l I Z card lt (ZF.exists_compositionInjection Z I gi.1 fi)

#print axioms issue30_read_signed_point
#print axioms issue30_local_global_agree
#print axioms issue30_cofinal_strict_pair
end UltimateL.Intro.WeakCollapse

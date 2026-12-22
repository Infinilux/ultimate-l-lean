import UltimateL_CaptureAbsolute

/-!
# Poveda Lemma 2.8, conditional on explicit large-cardinal and coding data

No stationarity or extension result is a hypothesis of `lemma_2_8`.
The two universes are kept separate. j is elementary; back is the
transitive inclusion, and f is the *old-domain* restriction of j.
`ReflectionData` describes the portion of the supercompactness argument
and the uniform definability work still to be supplied by a realization.
-/

namespace UltimateL.CaptureModel
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Stationary
open UltimateL.Prelim

universe u v
variable {M : Structure.{u}} {N : Structure.{v}}
    {k : Kind} {ω κ R b B E a S X A θ D T G : M.Domain}
    {r : M.Domain → M.Domain → Prop} {names : List M.Domain}

local notation "pairs(" C ")" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))

/-- These are *data*, not a derived large-cardinal equivalence. In
particular, the source family a is assumed to have an old copy in N.
The data contain neither the image of a small model nor a target
stationary condition, common extension, elementary witness, or club. -/
structure ReflectionData (M : Structure.{u}) (N : Structure.{v})
    (C : M.Models ZFC) (CN : N.Models ZFC)
    (k : Kind) (ω κ R B E a : M.Domain) (r : M.Domain → M.Domain → Prop) where
  j : M.Domain → N.Domain
  back : N.Domain → M.Domain
  el : Elementary M N j
  inc : TransitiveCopy N M back
  κ₀ : N.Domain
  R₀ : N.Domain
  B₀ : N.Domain
  a₀ : N.Domain
  bk : back κ₀ = κ
  br : back R₀ = R
  bb : back B₀ = B
  ba : back a₀ = a
  oldRank : V_d pairs(CN) κ₀ R₀
  moved : N.mem κ₀ (j κ)
  closed : TransitiveCopy.HasRelations M N back B₀
  f : N.Domain
  graph : N.IsSetFunctionFromTo pairs(CN) f B₀ (j B)
  restrict : ∀ x y, N.PairMember pairs(CN) x y f ↔ N.mem x B₀ ∧ j (back x) = y
  fixed : ∀ x, N.mem x R₀ → N.PairMember pairs(CN) x x f
  s : N.Domain → N.Domain → Prop
  n : Nat
  φ : Formula 1 (n+1)
  p : Fin n → M.Domain
  fc : φ.FreeClosed
  src : DefinesGood pairs(C) k ω κ r B E φ p
  tgt : DefinesGood pairs(CN) k (j ω) (j κ) s (j B) (j E) φ (fun i => j (p i))
  large : N.Domain
  trans : N.TransitiveSet large
  member : N.mem (j B) large
  fm : N.mem f large
  dom : N.Domain
  labels : N.Domain
  graphOp : N.Domain
  tuples : N.Domain
  sk : SkolemGraph pairs(CN) (j ω) large dom labels graphOp s
  seq : Fseq_space_d pairs(CN) (j ω) large tuples
  prod : N.IsCartesianProduct pairs(CN) dom labels tuples

variable {C : M.Models ZFC} {CN : N.Models ZFC}
local notation "I₀" => pairs(C)
local notation "J₀" => pairs(CN)

/-- Proof of the restricted, sufficient 2.8.1: the small family of
nonextendible elementary models is nonstationary. -/
theorem bad_nonstationary
    (hw : M.IsOmega ω) (above : M.mem ω κ)
    (reg : M.IsRegularCardinal I₀ κ) (strong : M.IsStrongLimitCardinal I₀ κ)
    (vr : V_d I₀ κ R) (pow : M.IsPowerSetOf B R)
    (pred : TowerPredense I₀ k ω R E)
    (bad : BadFamily I₀ k ω κ r B E a) (d : ReflectionData M N C CN k ω κ R B E a r) :
    ¬Fs_stationary_d I₀ ω B S a := by
  intro stat
  let Z := ZFC.models_zf_l C
  let K := ZF.modelsKP Z
  let ZN := ZFC.models_zf_l CN
  let L := ZF.modelsKP ZN
  have rb : Sub M R B := fun x hx => (pow x).mpr (v_transitive_l I₀ vr x hx)
  have kb : M.mem κ B := (pow κ).mpr (fun _ h => ZF.v_ordinal_mem_l I₀ Z vr h)
  have rb₀ : Sub N d.R₀ d.B₀ := d.inc.sub.mp (by rw [d.br, d.bb]; exact rb)
  have kb₀ : N.mem d.κ₀ d.B₀ := (d.inc.mem _ _).mp (by rw [d.bk,d.bb]; exact kb)
  have crit : N.PairMember J₀ d.κ₀ (d.j κ) d.f :=
    (d.restrict _ _).mpr ⟨kb₀, congrArg d.j d.bk⟩
  have ω₀ : d.back (d.j ω) = ω := by
    obtain ⟨w,wk,eq⟩ := d.inc.at_mem (y := d.κ₀) (x := ω) (by rw [d.bk]; exact above)
    have jww := ((d.restrict w w).mp
      (d.fixed w (ZF.v_ordinal_mem_l J₀ ZN d.oldRank wk))).2
    rw [eq] at jww
    rw [jww,eq]
  have w₀k : N.mem (d.j ω) d.κ₀ := (d.inc.mem _ _).mp (by rw [ω₀,d.bk]; exact above)
  have w₀b : Sub N (d.j ω) d.B₀ := fun x hx => rb₀ x
    (ZF.v_ordinal_mem_l J₀ ZN d.oldRank
      ((v_ordinal_l J₀ d.oldRank).transitive _ w₀k _ hx))
  have el : Elementary M N d.j := d.el
  have nw := el.omega hw
  have nr := el.regular K L reg
  have nv := el.rank K L vr
  have bv : N.mem d.B₀ (d.j R) := by
    obtain ⟨powR, pr⟩ := ZF.exists_powerSet ZN d.R₀
    apply v_subset_mem_l J₀ nv (v_power_mem_l J₀ nv nr.isLimitOrdinal
      (ZF.v_mem_l J₀ ZN d.oldRank nv d.moved) pr)
    intro x xb
    apply (pr x).mpr
    apply d.inc.sub.mp
    rw [d.br]
    apply (pow _).mp
    have xm := (d.inc.mem _ _).mpr xb
    rw [d.bb] at xm
    exact xm
  obtain ⟨P,_,tower⟩ := tower_exists CN k nw nr.isLimitOrdinal nv
  have old : Fs_stationary_d I₀ (d.back (d.j ω)) (d.back d.B₀) S (d.back d.a₀) := by
    rw [ω₀,d.bb,d.ba]; exact stat
  have small : ∀ m, M.mem m (d.back d.a₀) → Small I₀ k (d.back (d.j ω)) (d.back d.κ₀) m := by
    rw [ω₀,d.ba,d.bk]
    exact fun m hm => ((bad m).mp hm).2.1
  obtain ⟨ap,ua⟩ := d.inc.old_condition K L Z ZN nw d.closed w₀b nv nr.isLimitOrdinal
    bv tower.carrier old small
  have reflects : ∀ x y u v, N.PairMember J₀ x y d.f → N.PairMember J₀ u v d.f →
      N.mem y v → N.mem x u := by
    intro x y u v e e' h
    rw [← ((d.restrict _ _).mp e).2, ← ((d.restrict _ _).mp e').2] at h
    exact (d.inc.mem _ _).mp ((el.mem _ _).mp h)
  exact target_contradiction CN nw ((el.mem _ _).mpr above) nr
    (el.strongLimit K L strong) d.oldRank nv rb₀ (el.sub rb) d.member d.trans
    d.sk d.seq d.prod tower.carrier (el.predense K L pred) ap ua d.fm d.graph crit
    reflects d.fixed (moved_badness Z ZN d.el d.inc reg.isCardinal.1 above d.oldRank
      d.bk d.ba d.bb d.restrict d.fixed bad d.fc d.src d.tgt)

/-- A source condition X can be extended to capture E. The representation
of the family and sequence space in X and restricted Skolem graphs are
explicit hypotheses; see the module header. -/
theorem lemma_2_8
    (hw : M.IsOmega ω) (std : Omega_std_d ω) (above : M.mem ω κ)
    (reg : M.IsRegularCardinal I₀ κ) (strong : M.IsStrongLimitCardinal I₀ κ)
    (vr : V_d I₀ κ R) (pow : M.IsPowerSetOf B R)
    (vb : V_d I₀ b B) (kb : M.mem κ b)
    (pred : TowerPredense I₀ k ω R E) (below : Sub M E R)
    (bad : BadFamily I₀ k ω κ r B E a) (d : ReflectionData M N C CN k ω κ R B E a r)
    (rank : V_d I₀ θ A) (lim : M.IsLimitOrdinal θ)
    (sk : SkolemGraph I₀ ω A D T G r)
    (hx : XCond I₀ k ω κ r A names X)
    (seq : Fseq_space_d I₀ ω B S)
    (ax : M.mem a X) (sx : M.mem S X) (bx : M.mem B X)
    (code : BoundedGraphs I₀ ω A X R B T G r) :
    ∃ Y, XCond I₀ k ω κ r A names Y ∧ EndExt M κ (V_d I₀) Y X ∧ Ch_capture_d E Y :=
  lemma_2_8_of_nonstationary C hw std above reg.isCardinal rank lim vb vr kb below sk hx seq
    bad (bad_nonstationary hw above reg strong vr pow pred bad d) ax sx bx code

end UltimateL.CaptureModel

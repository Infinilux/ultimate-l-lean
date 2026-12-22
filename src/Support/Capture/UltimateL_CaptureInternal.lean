import UltimateL_CaptureNative

/-!
# Lemma 2.8 via a uniformly defined internal bad family

The target Skolem graphs and the formula defining good models are derived.
The large-cardinal data are isolated separately: source and target ZFC
structures, an elementary map with a critical point, transitive inclusion,
the restriction graph, old sets, and closure under old relations on B.
No closure or elementarity hypothesis on the bad models is needed.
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
    {k : Kind} {ω κ R b B E a S X A θ D T G W : M.Domain}
    {r : M.Domain → M.Domain → Prop} {names : List M.Domain}

local notation "pairs(" C ")" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))

/-- These are *data*, not a derived large-cardinal equivalence. In
particular, the source family a is assumed to have an old copy in N.
The data contain neither the image of a small model nor a target
stationary condition, common extension, elementary witness, or club. -/
structure SupercompactData (M : Structure.{u}) (N : Structure.{v})
    (C : M.Models ZFC) (CN : N.Models ZFC)
    (κ R B a : M.Domain) where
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

variable {C : M.Models ZFC} {CN : N.Models ZFC}
local notation "I₀" => pairs(C)
local notation "J₀" => pairs(CN)

/-- Proof of the restricted, sufficient 2.8.1: the small family of
nonextendible subsets is nonstationary. -/
theorem native_nonstationary
    (hw : M.IsOmega ω) (std : Omega_std_d ω) (above : M.mem ω κ)
    (reg : M.IsRegularCardinal I₀ κ) (strong : M.IsStrongLimitCardinal I₀ κ)
    (vr : V_d I₀ κ R) (pow : M.IsPowerSetOf B R)
    (vb : V_d I₀ b B) (wb : Sub M W B)
    (pred : TowerPredense I₀ k ω R E)
    (bad : NativeBad I₀ k ω κ B W E a) (d : SupercompactData M N C CN κ R B a) :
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
  have nwstd := d.inc.omega_std K L ω₀ std
  have nb := v_transitive_l J₀ (el.rank K L vb)
  obtain ⟨S',F,_,ff,internal⟩ := scalar_elementarity J₀ CN nw nb
    ⟨d.j κ, (el.mem _ _).mpr kb⟩ (el.sub wb)
  obtain ⟨p,hp⟩ := KP.exists_pair L F d.f
  obtain ⟨A,D,T,G,Q,ta,pa,bA,sk,seq,prod,_⟩ := large_skolem J₀ CN nw F p (d.j B)
  have fa := ta _ pa d.f ((hp _).mpr (Or.inr rfl))
  have Fa := ta _ pa F ((hp _).mpr (Or.inl rfl))
  obtain ⟨m,H,Y,ma,eh,fh,tr,_,sy,ext,cap⟩ := target_witness CN nw ((el.mem _ _).mpr above) nr
    (el.strongLimit K L strong) d.oldRank nv rb₀ (el.sub rb) bA ta
    sk seq prod tower.carrier (el.predense K L pred) ap ua fa d.graph crit reflects d.fixed Fa
  have msrc := (d.inc.mem _ _).mpr ma
  rw [d.ba] at msrc
  obtain ⟨mb,sm,no⟩ := (bad _).mp msrc
  apply no
  apply (native_image el K L k ω κ B W E (d.back m)).mp
  refine ⟨Y,internal Y tr.right (closed_trace L nwstd ta eh fh ff tr),sy,ext _ ?_,cap⟩
  have ini := d.inc.initial d.oldRank d.bk d.restrict d.fixed ZN
  intro y
  rw [el.small_image K L Z reg.isCardinal.1 above ini sm]
  constructor
  · rintro ⟨z, zm, zy⟩
    obtain ⟨x, xm, rfl⟩ := d.inc.at_mem zm
    have xb : M.mem (d.back x) (d.back d.B₀) := by rw [d.bb]; exact mb _ zm
    exact ⟨x,xm,(d.restrict x y).mpr ⟨(d.inc.mem _ _).mp xb,zy⟩⟩
  · rintro ⟨x,xm,h⟩
    exact ⟨d.back x,(d.inc.mem _ _).mpr xm,((d.restrict _ _).mp h).2⟩

/-- Lemma 2.8: source models must name the bad family and sequence
space. The witnesses for good traces are internal elementary models.
The graph-bounding condition is the local Skolem definability
requirement in the passage from a trace back to the original rank. -/
theorem native_lemma_2_8
    (hw : M.IsOmega ω) (std : Omega_std_d ω) (above : M.mem ω κ)
    (reg : M.IsRegularCardinal I₀ κ) (strong : M.IsStrongLimitCardinal I₀ κ)
    (vr : V_d I₀ κ R) (pow : M.IsPowerSetOf B R)
    (vb : V_d I₀ b B) (kb : M.mem κ b)
    (pred : TowerPredense I₀ k ω R E) (below : Sub M E R)
    (wb : Sub M W B)
    (data : ∀ a, NativeBad I₀ k ω κ B W E a →
      Nonempty (SupercompactData M N C CN κ R B a))
    (rank : V_d I₀ θ A) (lim : M.IsLimitOrdinal θ)
    (sk : SkolemGraph I₀ ω A D T G r)
    (hx : XCond I₀ k ω κ r A names X)
    (seq : Fseq_space_d I₀ ω B S)
    (named : ∀ a, NativeBad I₀ k ω κ B W E a → M.mem a X) (sx : M.mem S X) (bx : M.mem B X)
    (code : BoundedGraphs I₀ ω A X R B T G r) :
    ∃ Y, XCond I₀ k ω κ r A names Y ∧ EndExt M κ (V_d I₀) Y X ∧ Ch_capture_d E Y := by
  let Z := ZFC.models_zf_l C
  obtain ⟨a,bad⟩ := native_bad_exists I₀ Z k ω κ B W E
  obtain ⟨d⟩ := data a bad
  have ns := native_nonstationary (S := S) hw std above reg strong vr pow vb wb pred bad d
  obtain ⟨J, tj⟩ := KP.intersection_exists_d (ZF.modelsKP Z) X B
  have tj : Trace M X B J := tj
  have ba : Sub M B A := v_transitive_l I₀ rank B (hx.1.1 _ bx)
  have out := trace_outside_nonstationary C rank lim hx.1 std seq
    ⟨κ, ZF.v_ordinal_mem_l I₀ Z vb kb⟩ (fun m h => ((bad m).mp h).1) ns (named _ bad) sx bx tj
  have good : NativeGood I₀ k ω κ B W E J := by
    apply Classical.byContradiction
    intro no
    exact out ((bad J).mpr ⟨tj.right, hx.2.2.mono Z tj.left, no⟩)
  exact capture_lift C hw std above reg.isCardinal vb vr kb ba below sk hx tj
    (good.external Z hw (v_transitive_l I₀ vb)) code

end UltimateL.CaptureModel

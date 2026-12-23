import UltimateL_WoodinGHRealTableFusion
import UltimateL_WoodinGHTraceScope

/-! Extract a real witness, rather than just a low set, from ordinary
set-of-reals basis. All section parameters remain *reals*. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "H" => hod_model_l Z
local_alias "W" => ZFC.models_zf_l (hod_zfc Z)
local_alias "I" => kp_pair_l (ZF.modelsKP W)

private def Col (w f g C t z : M.Domain) : Prop := ∃ c, GhCodePair w f g z t c ∧ M.mem c C

private theorem makePairCols {w R f g D b : M.Domain} (real : Baire_d J w R)
    (idx : Kc_index_d J w f g) (dr : M.MemberSubset D R) (br : M.mem b R) :
    ∃ C, M.MemberSubset C R ∧ (∀ z, M.mem z R → (Col w f g C f z ↔ M.mem z D)) ∧
      ∀ z, M.mem z R → (Col w f g C g z ↔ z=b) := by
  obtainₛ C,read := ⟪c ∈ R | (∃ u ∈ D, GhCodePair(w,f,g,u,f,c)) ∨ GhCodePair(w,f,g,b,g,c)⟫
  have fn z (zr : M.mem z R) := fn0_of_function_l K ((real.2 z).mp zr)
  have ne := gh_index_distinct Z real.1 idx
  refine ⟨C,fun _ hc => ((read _).mp hc).1,?_,?_⟩
  · intro z zr
    constructor
    · rintro ⟨c,p,h⟩
      rcases ((read c).mp h).2 with ⟨a,ad,ac⟩|bc
      · exact (gh_codePair_inj Z idx (fn _ zr) idx.fst (fn _ (dr _ ad)) idx.fst p ac).1.symm ▸ ad
      · exact (ne (gh_codePair_inj Z idx (fn _ zr) idx.fst (fn _ br) idx.snd p bc).2).elim
    · intro zd
      obtain ⟨c,cc⟩ := gh_codePair_exists Z real.1 idx (fn _ zr) idx.fst
      exact ⟨c,cc,(read c).mpr ⟨(real.2 c).mpr (fn0_function_l K cc.1),.inl ⟨z,zd,cc⟩⟩⟩
  · intro z zr
    constructor
    · rintro ⟨c,p,h⟩
      rcases ((read c).mp h).2 with ⟨a,ad,ac⟩|bc
      · exact (ne (gh_codePair_inj Z idx (fn _ (dr _ ad)) idx.fst (fn _ zr) idx.snd ac p).2).elim
      · exact (gh_codePair_inj Z idx (fn _ zr) idx.snd (fn _ br) idx.snd p bc).1
    · rintro rfl
      obtain ⟨c,cc⟩ := gh_codePair_exists Z real.1 idx (fn _ br) idx.snd
      exact ⟨c,cc,(read c).mpr ⟨(real.2 c).mpr (fn0_function_l K cc.1),.inr cc⟩⟩

include Z in
private theorem firstCol {w R f g C : M.Domain} : ∃ D, ∀ z, M.mem z D ↔ M.mem z R ∧ Col w f g C f z := by
  obtainₛ D,h := ⟪z ∈ R | ∃ c ∈ C, GhCodePair(w,f,g,z,f,c)⟫
  exact ⟨D,fun z => (h z).trans (and_congr_right fun _ => exists_congr fun _ => and_comm)⟩

private noncomputable def colLeft : Rt_form_m 4 :=
  kc_rt_rename_m gh_real_edge_t (fun j => [0,2,2,3].get j)
private noncomputable def colRight : Rt_form_m 4 :=
  kc_rt_rename_m gh_real_edge_t (fun j => [0,3,2,3].get j)

private theorem colSyntax {w R C f g : M.Domain} (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (cs : M.MemberSubset C R) (z x : M.Domain) :
    (Rt_truth_d C R colLeft (fun i => [z,x,f,g].get i) ↔ Col w f g C f z) ∧
    (Rt_truth_d C R colRight (fun i => [z,x,f,g].get i) ↔ Col w f g C g z) := by
  constructor
  · apply (kc_rt_rename_truth_l gh_real_edge_t _ C R _).trans
    have eq : (fun i : Fin 4 => [z,x,f,g].get i) ∘ (fun j : Fin 4 => [0,2,2,3].get j) =
        fun i => [z,f,f,g].get i := funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))
    rw [eq]
    exact gh_real_edge_truth Z real idx.fst cs
  · apply (kc_rt_rename_truth_l gh_real_edge_t _ C R _).trans
    have eq : (fun i : Fin 4 => [z,x,f,g].get i) ∘ (fun j : Fin 4 => [0,3,2,3].get j) =
        fun i => [z,g,f,g].get i := funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))
    rw [eq]
    exact gh_real_edge_truth Z real idx.fst cs

private noncomputable def pinIff {n} (p q : Rt_form_m n) : Rt_form_m n :=
  .conj (.neg (.conj p (.neg q))) (.neg (.conj q (.neg p)))

private noncomputable def pinBody (p : Rt_form_m 4) : Rt_form_m 3 := .existsR (.conj
  (gh_rt_decode_m colLeft p id Fin.succ)
  (.forallR (pinIff (kc_rt_rename_m colRight (fun j => [0,2,3,4].get j)) (.equal 0 1))))

set_option maxHeartbeats 900000 in
private theorem pinBody_read {w R x f g C D : M.Domain} (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (vr : ∀ j : Fin 3, M.mem ([x,f,g].get j) R) (cs : M.MemberSubset C R)
    (rd : ∀ z, M.mem z D ↔ M.mem z R ∧ Col w f g C f z) (p : Rt_form_m 4) :
    Rt_truth_d C R (pinBody p) (fun i => [x,f,g].get i) ↔
    ∃ b, M.mem b R ∧ Rt_truth_d D R p (fun i => [b,x,f,g].get i) ∧
      ∀ z, M.mem z R → (Col w f g C g z ↔ z=b) := by
  let v : Fin 3 → M.Domain := fun i => [x,f,g].get i
  refine exists_congr fun b => and_congr_right fun br => and_congr ?_ ?_
  · let s : Fin 4 → M.Domain := Fin.cases b v
    have eq : s ∘ id = fun i => [b,x,f,g].get i := funext (Fin.cases rfl (fun _ => rfl))
    have val : ∀ i, M.mem ((s ∘ id) i) R := Fin.cases br vr
    have yes := gh_rt_decode_truth (D := C) colLeft p id Fin.succ s (E := D)
      (fun z zr => ((rd z).trans (and_iff_right zr)).trans (by
        have eq' : Fin.cases z (s ∘ Fin.succ) = fun i => [z,x,f,g].get i :=
          funext (Fin.cases rfl (fun _ => rfl))
        exact (colSyntax Z real idx cs z x).1.symm.trans (Iff.of_eq (congrArg (Rt_truth_d C R colLeft) eq'.symm)))) val
    exact yes.trans (Iff.of_eq (congrArg (Rt_truth_d D R p) eq))
  · refine forall_congr' fun z => forall_congr' fun _ => ?_
    let s : Fin 5 → M.Domain := Fin.cases z (Fin.cases b v)
    let t : Fin 4 → Fin 5 := fun j => [0,2,3,4].get j
    have eq : s ∘ t = fun i => [z,x,f,g].get i :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))
    have a := kc_rt_rename_truth_l colRight t C R s
    rw [eq] at a
    have h := a.trans (colSyntax Z real idx cs z x).2
    change (¬(_ ∧ ¬z=b) ∧ ¬(z=b ∧ ¬_)) ↔ _
    rw [h]
    by_cases c : Col w f g C g z <;> by_cases e : z=b <;> simp [c,e]

/-- The basis required here has ordinary real parameters only. The designated
real may vary; the two fixed real indices never vary. -/
def GhOrdinaryBasisAt (R x f g : M.Domain) : Prop :=
  ∀ p : Rt_form_m 3, (∃ E, M.MemberSubset E R ∧ Rt_truth_d E R p (fun j => [x,f,g].get j)) →
    ∃ E, M.MemberSubset E R ∧ Rt_truth_d E R p (fun j => [x,f,g].get j) ∧ GhDelta21 R x f g E

private theorem second_col_low {R w x f g C : M.Domain} (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (cs : M.MemberSubset C R) (low : GhSigma21 R x f g (fun c => M.mem c C)) :
    GhSigmaAt R (fun j : Fin 3 => [x,f,g].get j) (Col w f g C g) := by
  obtain ⟨σ,read⟩ := low
  let pair : Fin 5 → Fin 5 := fun j => [1,4,3,4,0].get j
  let coord : Fin 4 → Fin 5 := fun j => [0,2,3,4].get j
  refine ⟨.existsR (.conj (kc_rt_rename_m ghTablePair pair) (kc_rt_rename_m σ coord)),fun z zr => ?_⟩
  let v : Fin 3 → M.Domain := fun j => [x,f,g].get j
  let s (c : M.Domain) : Fin 5 → M.Domain := Fin.cases c (Fin.cases z v)
  have gr := (real.2 g).mpr (fn0_function_l K idx.snd)
  have tag D c (cr : M.mem c R) : Rt_truth_d D R (kc_rt_rename_m ghTablePair pair) (s c) ↔ GhCodePair w f g z g c := by
    have eq : s c ∘ pair = fun j => [z,g,f,g,c].get j := funext (Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))))
    exact (kc_rt_rename_truth_l ghTablePair pair D R (s c)).trans
      ((Iff.of_eq (congrArg (Rt_truth_d D R ghTablePair) eq)).trans (gh_table_pair Z real idx zr gr cr))
  have bit D c : Rt_truth_d D R (kc_rt_rename_m σ coord) (s c) ↔ Rt_truth_d D R σ (fun i => [c,x,f,g].get i) := by
    have eq : s c ∘ coord = fun i => [c,x,f,g].get i :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))
    exact (kc_rt_rename_truth_l σ coord D R (s c)).trans (Iff.of_eq (congrArg (Rt_truth_d D R σ) eq))
  constructor
  · rintro ⟨c,p,cc⟩
    obtain ⟨D,ds,hit⟩ := (read c (cs _ cc)).mp cc
    exact ⟨D,ds,c,cs _ cc,(tag D c (cs _ cc)).mpr p,(bit D c).mpr hit⟩
  · rintro ⟨D,ds,c,cr,p,hit⟩
    exact ⟨c,(tag D c cr).mp p,(read c cr).mpr ⟨D,ds,(bit D c).mp hit⟩⟩

/-- An application of the ordinary one-predicate basis also chooses a real
whose singleton is Σ²₁ in the same real parameters. Existence of that real
is *not* part of the basis assumed. -/
theorem gh_real_singleton_of_ordinary_basis {w R x f g : M.Domain} (real : Baire_d J w R)
    (idx : Kc_index_d J w f g) (vr : ∀ j : Fin 3, M.mem ([x,f,g].get j) R)
    (p : Rt_form_m 4) (start : ∃ D b, M.MemberSubset D R ∧ M.mem b R ∧
      Rt_truth_d D R p (fun j => [b,x,f,g].get j)) (basis : GhOrdinaryBasisAt R x f g) :
    ∃ D b, M.MemberSubset D R ∧ M.mem b R ∧ Rt_truth_d D R p (fun j => [b,x,f,g].get j) ∧
      GhSigmaAt R (fun j : Fin 3 => [x,f,g].get j) (fun y => y=b) := by
  have nonempty : ∃ C, M.MemberSubset C R ∧ Rt_truth_d C R (pinBody p) (fun i => [x,f,g].get i) := by
    obtain ⟨D,b,ds,br,hit⟩ := start
    obtain ⟨C,cs,left,right⟩ := makePairCols Z real idx ds br
    have read z : M.mem z D ↔ M.mem z R ∧ Col w f g C f z :=
      ⟨fun h => ⟨ds _ h,(left z (ds _ h)).mpr h⟩,fun ⟨zr,h⟩ => (left z zr).mp h⟩
    exact ⟨C,cs,(pinBody_read Z real idx vr cs read p).mpr ⟨b,br,hit,right⟩⟩
  obtain ⟨C,cs,yes,low⟩ := basis (pinBody p) nonempty
  obtain ⟨D,rd⟩ := firstCol (w := w) (R := R) (f := f) (g := g) (C := C) Z
  obtain ⟨b,br,hit,single⟩ := (pinBody_read Z real idx vr cs rd p).mp yes
  obtain ⟨σ,read⟩ := second_col_low Z real idx cs low.1
  exact ⟨D,b,fun _ h => ((rd _).mp h).1,br,hit,σ,fun z zr => (single z zr).symm.trans (read z zr)⟩

private def pose {α : Type} {n} (y x f g : α) (u : Fin n → α) : Fin (n+4) → α :=
  Fin.cases y (Fin.cases x (Fin.cases f (Fin.cases g u)))

private def keepSlots {n} : Fin ((n+1)+4) → Fin ((n+4)+2) := Fin.cases 2 (Fin.cases 1
  (Fin.cases 4 (Fin.cases 5 (Fin.cases 0 (fun i => i.succ.succ.succ.succ.succ.succ)))))

private noncomputable def foldPair {n} (p : Rt_form_m ((n+1)+4)) : Rt_form_m (n+4) :=
  .existsR (.existsR (.conj (kc_rt_rename_m ghTablePair (fun i => [1,0,4,5,3].get i))
    (kc_rt_rename_m p keepSlots)))

private theorem foldPair_read {R w x f g c : M.Domain} (real : Baire_d J w R)
    (idx : Kc_index_d J w f g) (xr : M.mem x R) {n} (u : Fin (n+1) → M.Domain)
    (ur : ∀ i, M.mem (u i) R) (pair : GhCodePair w f g x (u 0) c)
    (E y) (p : Rt_form_m ((n+1)+4)) :
    Rt_truth_d E R (foldPair p) (pose y c f g (u ∘ Fin.succ)) ↔ Rt_truth_d E R p (pose y x f g u) := by
  let s (a b : M.Domain) : Fin ((n+4)+2) → M.Domain := Fin.cases b (Fin.cases a (pose y c f g (u ∘ Fin.succ)))
  let t : Fin 5 → Fin ((n+4)+2) := fun i => [1,0,4,5,3].get i
  have cr := (real.2 c).mpr (fn0_function_l K pair.1)
  have tag a b (ar : M.mem a R) (br : M.mem b R) :
      Rt_truth_d E R (kc_rt_rename_m ghTablePair t) (s a b) ↔ GhCodePair w f g a b c := by
    have eq : s a b ∘ t = fun i => [a,b,f,g,c].get i := funext (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))))
    exact (kc_rt_rename_truth_l _ _ E R _).trans
      ((Iff.of_eq (congrArg (Rt_truth_d E R ghTablePair) eq)).trans (gh_table_pair Z real idx ar br cr))
  have eq : s x (u 0) ∘ keepSlots = pose y x f g u := funext (Fin.cases rfl (Fin.cases rfl
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))))))
  have recover := (kc_rt_rename_truth_l p keepSlots E R _).trans (Iff.of_eq (congrArg (Rt_truth_d E R p) eq))
  constructor
  · rintro ⟨a,ar,b,br,ab,yes⟩
    have fn z (hz : M.mem z R) := fn0_of_function_l K ((real.2 z).mp hz)
    obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx (fn _ ar) (fn _ br) (fn _ xr) (fn _ (ur 0)) ((tag a b ar br).mp ab) pair
    exact recover.mp yes
  · intro h
    exact ⟨x,xr,u 0,ur 0,(tag x (u 0) xr (ur 0)).mpr pair,recover.mpr h⟩

set_option maxHeartbeats 1400000 in
private theorem oldHit {w r f g : H.Domain} {R : M.Domain} (lower : Baire_d I w r)
    (real : Baire_d J w.val R) (idx : Kc_index_d I w f g)
    (basis : ∀ t : H.Domain, H.mem t r → GhOrdinaryBasisAt R t.val f.val g.val)
    {n} (x : H.Domain) (xr : H.mem x r) (u : Fin n → H.Domain) (ur : ∀ i, H.mem (u i) r)
    (p : Rt_form_m (n+4))
    (start : ∃ D y, M.MemberSubset D R ∧ M.mem y R ∧ Rt_truth_d D R p (pose y x.val f.val g.val (Subtype.val ∘ u))) :
    ∃ b : H.Domain, H.mem b r ∧ ∃ E, M.MemberSubset E R ∧ Rt_truth_d E R p (pose b.val x.val f.val g.val (Subtype.val ∘ u)) := by
  let e := ghHodIncl Z
  have up := idx.image_l W Z e.map e.inj e.full lower.1
  have im z (zr : H.mem z r) : M.mem (e.map z) R := real_image Z e.inj e.full W lower real zr
  induction n generalizing x with
  | zero =>
    let v : Fin 3 → M.Domain := fun i => [x.val,f.val,g.val].get i
    have vr : ∀ i,M.mem (v i) R := Fin.cases (im x xr) (Fin.cases ((real.2 _).mpr (fn0_function_l K up.fst))
      (Fin.cases ((real.2 _).mpr (fn0_function_l K up.snd)) (fun i => i.elim0)))
    have eq y : pose y x.val f.val g.val (Subtype.val ∘ u) = fun i => [y,x.val,f.val,g.val].get i :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))
    obtain ⟨D,y,ds,yr,hit⟩ := start
    obtain ⟨E,b,er,br,yes,sg⟩ := gh_real_singleton_of_ordinary_basis Z real up vr p ⟨D,y,ds,yr,eq y ▸ hit⟩ (basis x xr)
    have vo : ∀ i, Od_d (v i) := Fin.cases (hod_od_l x.property) (Fin.cases (hod_od_l f.property)
      (Fin.cases (hod_od_l g.property) (fun i => i.elim0)))
    let a : H.Domain := ⟨b,gh_hod_real_of_od Z real br (gh_od_of_real_pin Z real br vo sg)⟩
    have ar := (lower.2 a).mpr (fn0_function_l (ZF.modelsKP W)
      ((rq_fn_image_l W Z e.map e.inj e.full w w a).mpr (fn0_of_function_l K ((real.2 b).mp br))))
    exact ⟨a,ar,E,er,(eq b).symm ▸ yes⟩
  | succ n ih =>
    have fn z (zr : H.mem z r) := fn0_of_function_l (ZF.modelsKP W) ((lower.2 z).mp zr)
    obtain ⟨c,pair⟩ := gh_codePair_exists W lower.1 idx (fn x xr) (fn (u 0) (ur 0))
    have cr := (lower.2 c).mpr (fn0_function_l (ZF.modelsKP W) pair.1)
    have top := gh_code_pair_image W Z e pair
    have eq D y := foldPair_read Z real up (im x xr) (Subtype.val ∘ u) (fun i => im _ (ur i)) top D y p
    obtain ⟨D,y,ds,yr,pass⟩ := start
    obtain ⟨b,br,E,er,yes⟩ := ih c cr (u ∘ Fin.succ) (fun i => ur i.succ) (foldPair p)
      ⟨D,y,ds,yr,(eq D y).mpr pass⟩
    exact ⟨b,br,E,er,(eq E b.val).mp yes⟩

/-- All varying old real parameters may be retained, in their original order.
They are folded pair by pair to an old real using the *fixed internal* HOD
indices. Only ordinary one-set basis at old parameter triples is needed. -/
theorem gh_old_hit_of_ordinary_basis {w r f g : H.Domain} {R : M.Domain}
    (lower : Baire_d I w r) (real : Baire_d J w.val R) (idx : Kc_index_d I w f g)
    (basis : ∀ t : H.Domain, H.mem t r → GhOrdinaryBasisAt R t.val f.val g.val)
    {n} (v : Fin n → H.Domain) (vr : ∀ i, H.mem (v i) r) (p : Rt_form_m (n+1))
    (start : ∃ D y, M.MemberSubset D R ∧ M.mem y R ∧ Rt_truth_d D R p (Fin.cases y (Subtype.val ∘ v))) :
    ∃ b : H.Domain, H.mem b r ∧ ∃ E, M.MemberSubset E R ∧ Rt_truth_d E R p (Fin.cases b.val (Subtype.val ∘ v)) := by
  let t : Fin (n+1) → Fin (n+4) := Fin.cases 0 (fun i => i.succ.succ.succ.succ)
  have eq D y : Rt_truth_d D R (kc_rt_rename_m p t) (pose y f.val f.val g.val (Subtype.val ∘ v)) ↔
      Rt_truth_d D R p (Fin.cases y (Subtype.val ∘ v)) :=
    (kc_rt_rename_truth_l p t D R _).trans (Iff.of_eq (congrArg (Rt_truth_d D R p) (funext (Fin.cases rfl (fun _ => rfl)))))
  obtain ⟨D,y,ds,yr,h⟩ := start
  obtain ⟨b,br,E,er,yes⟩ := oldHit Z lower real idx basis f ((lower.2 f).mpr (fn0_function_l (ZF.modelsKP W) idx.fst))
    v vr (kc_rt_rename_m p t) ⟨D,y,ds,yr,(eq D y).mpr h⟩
  exact ⟨b,br,E,er,(eq E b.val).mp yes⟩

private theorem val_prepend {k n} (v : Fin k → H.Domain) (u : Fin n → H.Domain) :
    Subtype.val ∘ ghPrepend v u = ghPrepend (Subtype.val ∘ v) (Subtype.val ∘ u) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext i
    exact Fin.cases rfl (fun j => congrFun (ih (fun l => u l.succ)) j) i

/-- A uniform positive definition for a finite query now gives a genuine old
real in every nonempty row with old parameters, by ordinary basis only. -/
theorem gh_hits_of_ordinary_sigma_rows {w r f g : H.Domain} {R E : M.Domain}
    (lower : Baire_d I w r) (upper : Baire_d J w.val R) (idx : Kc_index_d I w f g)
    (basis : ∀ t : H.Domain, H.mem t r → GhOrdinaryBasisAt R t.val f.val g.val)
    {k} (v : Fin k → H.Domain) (vr : ∀ j, H.mem (v j) r)
    {qs} (rows : GhSigmaRows R E (Subtype.val ∘ v) qs) : GhFiniteHits Z r R E qs := by
  intro n p h u ur nonempty
  let e := ghHodIncl Z
  have up i : M.mem (u i).val R := real_image Z e.inj e.full W lower upper (ur i)
  obtain ⟨θ,read⟩ := rows p h
  obtain ⟨y,yr,yes⟩ := nonempty
  obtain ⟨D,dr,pass⟩ := (read (Subtype.val ∘ u) up y yr).mp yes
  have rv := gh_prepend_all (P := fun a => H.mem a r) vr ur
  have eq := val_prepend Z v u
  rw [← eq] at pass
  obtain ⟨b,br,F,fs,hit⟩ := gh_old_hit_of_ordinary_basis Z lower upper idx basis (ghPrepend v u) rv θ ⟨D,y,dr,yr,pass⟩
  rw [eq] at hit
  exact ⟨b,br,(read (Subtype.val ∘ u) up b.val (real_image Z e.inj e.full W lower upper br)).mpr ⟨F,fs,hit⟩⟩

/-- The very same set satisfies the initial test, has a low definition and
returns an old real in every required nonempty row. Only ordinary one-set
basis at triples (old real, fixed old indices) is assumed. -/
theorem gh_low_finite_hits_of_ordinary_basis {w r x f g : H.Domain} {R : M.Domain}
    (lower : Baire_d I w r) (upper : Baire_d J w.val R) (idx : Kc_index_d I w f g)
    (xr : H.mem x r) (basis : ∀ t : H.Domain, H.mem t r → GhOrdinaryBasisAt R t.val f.val g.val)
    (test : Rt_form_m 3) (qs : List GhRealQuery)
    (start : ∃ E, M.MemberSubset E R ∧ Rt_truth_d E R test (fun j => [x.val,f.val,g.val].get j)) :
    ∃ E, M.MemberSubset E R ∧ Rt_truth_d E R test (fun j => [x.val,f.val,g.val].get j) ∧
      GhDelta21 R x.val f.val g.val E ∧ GhFiniteHits Z r R E qs := by
  let e := ghHodIncl Z
  let v : Fin 3 → H.Domain := fun i => [x,f,g].get i
  have vr : ∀ j, H.mem (v j) r := Fin.cases xr (Fin.cases ((lower.2 _).mpr (fn0_function_l (ZF.modelsKP W) idx.fst))
    (Fin.cases ((lower.2 _).mpr (fn0_function_l (ZF.modelsKP W) idx.snd)) (fun i => i.elim0)))
  have eq : (Subtype.val ∘ v : Fin 3 → M.Domain) = fun j => [x.val,f.val,g.val].get j :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))
  have vs j : M.mem ((Subtype.val ∘ v) j) R := real_image Z e.inj e.full W lower upper (vr j)
  rw [eq] at vs
  obtain ⟨E,er,ok,low,rows⟩ := gh_fuse_finite_real_queries Z upper (idx.image_l W Z e.map e.inj e.full lower.1) vs test qs start (basis x xr)
  exact ⟨E,er,ok,low,gh_hits_of_ordinary_sigma_rows Z lower upper idx basis v vr (eq.symm ▸ rows)⟩

#print axioms gh_low_finite_hits_of_ordinary_basis
#print axioms gh_hits_of_ordinary_sigma_rows

#print axioms gh_old_hit_of_ordinary_basis

#print axioms gh_real_singleton_of_ordinary_basis

end UltimateL.Intro.RankMarker

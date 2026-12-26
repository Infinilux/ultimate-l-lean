import UltimateL_WoodinHCNameForward

/-! Downward reading of a guessed set-of-reals code. The smaller
membership graph is well founded because it is the actual restriction
of the larger relation, not by an assumption of external well-foundedness. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.Intro.Remark44.Bounded
open UltimateL.Sealing LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {N : Structure.{u}} {M : Structure.{v}}

structure GhHcComparison {W : N.Models ZF} {Z : M.Models ZF}
    (p : GhNameQueryData W) (q : GhNameQueryData Z) (e : FullMap N M) : Prop where
  omega : e.map p.ω = q.ω
  fst : e.map p.f = q.f
  snd : e.map p.g = q.g
  elem : ∀ {n} (φ : Kh_form_m n) (v : Fin n → N.Domain), (∀ i, p.HC (v i)) →
    (Kh_truth_d p.E p.HC φ v ↔ Kh_truth_d q.E q.HC φ (e.map ∘ v))

variable {W : N.Models ZF} {Z : M.Models ZF}
    {p : GhNameQueryData W} {q : GhNameQueryData Z} {e : FullMap N M}
    (c : GhHcComparison p q e)
include c

theorem gh_hc_old_edge {a b : N.Domain}
    (ha : N.mem a p.R) (hb : N.mem b p.R) :
    Rd_entry_d a b p.P ↔ Rd_entry_d (e.map a) (e.map b) q.P := by
  let v : Fin 5 → N.Domain := fun i => [a,b,p.ω,p.f,p.g].get i
  have hv : ∀ i, p.HC (v i) := Fin.cases (p.cover _ ha) (Fin.cases (p.cover _ hb)
    (Fin.cases p.wH (Fin.cases p.fH (Fin.cases p.gH (fun i => i.elim0)))))
  have eq : e.map ∘ v = (fun i : Fin 5 => [e.map a,e.map b,q.ω,q.f,q.g].get i) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases c.omega (Fin.cases c.fst
      (Fin.cases c.snd (fun i => i.elim0))))))
  have hit := c.elem hc_name_edge v hv
  rw [eq] at hit
  exact (hc_name_edge_truth W p.trans p.real p.cover p.wH p.fH p.gH p.read a b ha hb).symm.trans
    (hit.trans (hc_name_edge_truth Z q.trans q.real q.cover q.wH q.fH q.gH q.read _ _
      (real_image Z e.inj e.full W p.real q.real ha) (real_image Z e.inj e.full W p.real q.real hb)))

/-- Taking a minimum in the larger actual image subset descends the
proper set-internal well-foundedness statement. -/
theorem gh_hc_wf_down (wf : Wf_rel_d q.R q.P) : Wf_rel_d p.R p.P := by
  intro A sub hne
  have sub' : M.MemberSubset (e.map A) q.R := fun y hy => by
    obtain ⟨x,hx,rfl⟩ := (e.full A y).mp hy
    exact real_image Z e.inj e.full W p.real q.real (sub x hx)
  obtain ⟨a,ha⟩ := hne
  obtain ⟨y,hy,min⟩ := wf (e.map A) sub' ⟨e.map a,e.mem.mpr ha⟩
  obtain ⟨b,hb,rfl⟩ := (e.full A y).mp hy
  exact ⟨b,hb,fun x hx xb => min (e.map x) (e.mem.mpr hx)
    ((gh_hc_old_edge c (sub x hx) (sub b hb)).mp xb)⟩

/-- Predecessor equivalence substitutes into a membership argument:
this is a fixed pure sentence with an unused external dummy name. -/
noncomputable def gh_raw_congr_m : Formula 1 1 :=
  .forallE (.forallE (.imp (Formula.extensionalEq (.bound 1) .newest)
    (.forallE (.imp (.mem (.bound 2) .newest) (.mem (.bound 1) .newest)))))

omit c in
theorem gh_raw_congr_closed : gh_raw_congr_m.FreeClosed :=
  ⟨Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)),⟨rfl,rfl⟩,rfl,rfl⟩

omit c in
theorem gh_raw_congr_read {U : Structure.{u}} (x : U.Domain) :
    Formula.satisfies (⟨fun _ => x,fun _ => x⟩ : Env U 1) gh_raw_congr_m ↔
      ∀ a b : U.Domain, U.SameMembers a b → ∀ o, U.mem a o → U.mem b o := by
  simp only [gh_raw_congr_m,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
    Formula.satisfies_extensionalEq_iff,Formula.satisfies_mem_iff]
  rfl

theorem gh_hc_congr_down {hY F : M.Domain} (wf : Wc_map_d q.R q.P hY F)
    (edge : ∀ a b x y, Rd_entry_d a x F → Rd_entry_d b y F →
      (Rd_entry_d a b q.P ↔ M.mem x y)) :
    ∀ a b, N.mem a p.R → N.mem b p.R →
      (∀ t, N.mem t p.R → (Rd_entry_d t a p.P ↔ Rd_entry_d t b p.P)) →
        ∀ o, N.mem o p.R → Rd_entry_d a o p.P → Rd_entry_d b o p.P := by
  obtain ⟨a,ha⟩ := p.hne
  let x : p.raw.Domain := ⟨a,ha⟩
  let y : q.raw.Domain := ⟨e.map a,real_image Z e.inj e.full W p.real q.real ha⟩
  have big := (gh_raw_congr_read y).mpr
    (fun a b eq o => gh_forward_congr Z wf edge a.val b.val a.property b.property
      (fun t ht => eq ⟨t,ht⟩) o.val o.property)
  have sml := (gh_raw_congr_read x).mp
    ((hc_name_query_down Z W p q e.map c.omega c.fst c.snd c.elem (a := x) (b := y)
      rfl gh_raw_congr_m gh_raw_congr_closed).mpr big)
  intro a b ha hb h o ho
  exact sml ⟨a,ha⟩ ⟨b,hb⟩ (fun t => h t.val t.property) ⟨o,ho⟩

/-- Once the exact HC comparison and literal seed/real anchoring are
supplied, reconstruct the actual smaller Jensen level and its OD
definition. Neither well-foundedness nor congruence of the smaller
graph is assumed. -/
theorem gh_jensen_decode_down {hY F : M.Domain}
    {T x G : N.Domain} {s y : p.raw.Domain} {s' y' : q.raw.Domain}
    (cs : e.map s.val = s'.val) (cy : e.map y.val = y'.val)
    (wf : Wc_map_d q.R q.P hY F)
    (edge : ∀ a b x y, Rd_entry_d a x F → Rd_entry_d b y F →
      (Rd_entry_d a b q.P ↔ M.mem x y))
    (ready : Formula.satisfies (⟨fun _ => s',fun _ => s'⟩ : Env q.raw 1) (jensenReady_m .newest))
    (od : RawDefinedAt Z (P := q.P) q.hne y')
    (dc : Dc_d (kp_pair_l (ZF.modelsKP W)) p.ω)
    (tr : N.TransitiveSet T)
    (chart : ∀ s a, Rd_entry_d s a G → N.mem a p.R)
    (pred : ∀ s a, Rd_entry_d s a G → ∀ b, N.mem b p.R →
      (Rd_entry_d b a p.P ↔ ∃ t, N.mem t s ∧ Rd_entry_d t b G))
    (full : ∀ s a t, Rd_entry_d s a G → N.mem t s → ∃ b, Rd_entry_d t b G)
    (sn : Rd_entry_d T s.val G) (yn : Rd_entry_d x y.val G) :
    ∃ β Y C, Wc_map_d p.R p.P Y C ∧ PartialRealCode (M := N) p.R Y C ∧
      Ja_d (M := N) T β Y ∧ DefinedOn (M := N) Y x := by
  obtain ⟨lowR,lowOD⟩ := hc_jensen_ready_and_od_down Z W p q e.map c.omega c.fst c.snd c.elem cs cy ready od
  have lowWF := gh_hc_wf_down c (wf.well_founded_l (ZF.modelsKP Z))
  obtain ⟨θ,th⟩ := theta_exists W p.R
  obtain ⟨β,Y,C,f,part,_,jv,df⟩ := decode_jensen_below_theta W p.hne dc th
    (fun _ => id) tr (fun v vf => wf_no_desc_l W p.real.1 lowWF vf)
    (gh_hc_congr_down c wf edge) chart pred full sn yn lowR lowOD
  exact ⟨β,Y,C,f,part,jv,df⟩

section Cut
variable (d : RankCut W) (k : (d.model W).Models ZF)
local_alias "K" => d.model W
local_alias "J" => kp_pair_l (ZF.modelsKP k)

include k in
set_option maxHeartbeats 1200000 in
/-- The cut version of the §9.3 conclusion: the actual decoded
parameter is internally UB in the cut and its Jensen level gives the
same real's ordinal definition. UB is received as a separately stated
local certificate; this theorem does not prove GH Lemma 9.2. -/
theorem gh_jensen_cut_capture {w r Γ x : K.Domain}
    {hY F : M.Domain} {T B G : N.Domain} {s y : p.raw.Domain} {s' y' : q.raw.Domain}
    (top : TopGamma (M := K) w r Γ) (rEq : p.R = r.val)
    (cs : e.map s.val = s'.val) (cy : e.map y.val = y'.val)
    (wf : Wc_map_d q.R q.P hY F)
    (edge : ∀ a b x y, Rd_entry_d a x F → Rd_entry_d b y F →
      (Rd_entry_d a b q.P ↔ M.mem x y))
    (ready : Formula.satisfies (⟨fun _ => s',fun _ => s'⟩ : Env q.raw 1) (jensenReady_m .newest))
    (od : RawDefinedAt Z (P := q.P) q.hne y')
    (dc : Dc_d (kp_pair_l (ZF.modelsKP W)) p.ω)
    (sub : N.MemberSubset B r.val) (ub : LocalUBAt W d w.val r.val B)
    (seed : Seed (M := N) B r.val T)
    (chart : ∀ s a, Rd_entry_d s a G → N.mem a p.R)
    (pred : ∀ s a, Rd_entry_d s a G → ∀ b, N.mem b p.R →
      (Rd_entry_d b a p.P ↔ ∃ t, N.mem t s ∧ Rd_entry_d t b G))
    (full : ∀ s a t, Rd_entry_d s a G → N.mem t s → ∃ b, Rd_entry_d t b G)
    (sn : Rd_entry_d T s.val G) (yn : Rd_entry_d x.val y.val G) :
    ∃ b t β U : K.Domain, b.val = B ∧ t.val = T ∧ K.mem b Γ ∧
      Seed (M := K) b r t ∧ Ja_d (M := K) t β U ∧ DefinedOn (M := K) U x := by
  obtain ⟨β,Y,C,_,part,lev,defn⟩ := gh_jensen_decode_down c cs cy wf edge ready od dc seed.transitive
    chart pred full sn yn
  have part' : PartialRealCode (M := N) r.val Y C := rEq ▸ part
  obtain ⟨θ,ht⟩ := theta_exists W r.val
  have lt := partial_level_below_theta W ht seed.transitive lev part'
  have low := (v_ordinal_l (kp_pair_l (ZF.modelsKP W)) d.rank).transitive θ (theta_below_cut W d k ht) β lt
  obtain ⟨b,t,bB,tT,seedK⟩ := seed_at_cut W d k (r := r) sub seed
  have br : K.MemberSubset b r := fun z hz => sub z.val (bB ▸ hz)
  have uv : LocalUBAt W d w.val r.val b.val := bB.symm ▸ ub
  have bΓ := (top b).mpr ⟨br,cut_ub_local W d k uv⟩
  have actual : Ja_d (M := N) t.val β Y := tT.symm ▸ lev
  obtain ⟨β',U,_,_,lev',defn'⟩ := level_down W d k low actual defn
  exact ⟨b,t,β',U,bB,tT,bΓ,seedK,lev',defn'⟩

end Cut

#print axioms gh_hc_old_edge
#print axioms gh_hc_wf_down
#print axioms gh_hc_congr_down
#print axioms gh_jensen_decode_down
#print axioms gh_jensen_cut_capture
end UltimateL.Intro.RankMarker

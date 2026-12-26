import UltimateL_WoodinHCJensenInterpret

/-! The fixed Jensen-language queries on the membership column of a
set-of-reals code. The only HC parameters for pairing real names are
the same two real coding columns and the shared internal omega. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.Intro.Remark44.Bounded
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- The real c encodes the ordered pair of real names x,y. The
natural-number decoding uses two real graphs, so the coordinate
test is bounded in the actual HC universe. -/
set_predicate GhCodePair / ghCodePair_m (w f g x y c) in M :=
  ⟪Fn0_d(w,w,c) ∧ ∀ i ∈ w, ∀ a ∈ w, ∀ b ∈ w, ∀ z ∈ w,
    rd_entry0_sat_l(i,a,x) → rd_entry0_sat_l(i,b,y) → rd_entry0_sat_l(i,z,c) →
      (rd_entry0_sat_l(z,a,f) ∧ rd_entry0_sat_l(z,b,g))⟫

private theorem ghCodePair_delta {n} (w f g x y c : Term n) :
    (ghCodePair_m w f g x y c).IsDelta0 :=
  .conj (fn0_delta_l ..) (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _
    (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..)
      (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))))))))

noncomputable def hc_name_guard : Kh_form_m 4 :=
  Kh_form_m.of_formula_l (fn0_m (.bound 1) (.bound 1) .newest) (fn0_m_freeClosed _ _ _ rfl rfl rfl)

noncomputable def hc_name_edge : Kh_form_m 5 :=
  .existsE (.conj
    (Kh_form_m.of_formula_l (ghCodePair_m (.bound 3) (.bound 4) (.bound 5) (.bound 1)
      (.bound 2) .newest) (ghCodePair_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl))
    (.holds 0))

include Z in
/-- Read the exact relation from a set of reals by separation. A graph
sitting in the external model is not needed as an input to decoding. -/
theorem hc_name_edges {ω R f g E : M.Domain} :
    ∃ P, M.IsSetRelationOn I P R ∧ ∀ a b, Rd_entry_d a b P ↔
      M.mem a R ∧ M.mem b R ∧ ∃ c, GhCodePair ω f g a b c ∧ M.mem c E := by
  obtainₛ P,hP,read := ⟪a,b ∈ R | ∃ c ∈ E, GhCodePair(ω,f,g,a,b,c)⟫ using I
  exact ⟨P,hP,fun a b => (read a b).trans
    (and_congr_right fun _ => and_congr_right fun _ => exists_congr fun _ => and_comm)⟩

include Z in
theorem hc_name_guard_truth {ω R f g E : M.Domain} {HC : M.Domain → Prop}
    (trans : ∀ x, HC x → ∀ y, M.mem y x → HC y)
    (real : Baire_d I ω R) (wH : HC ω) (fH : HC f) (gH : HC g)
    (a : M.Domain) (aH : HC a) :
    Kh_truth_d E HC hc_name_guard (fun i => [a,ω,f,g].get i) ↔ M.mem a R := by
  let v : Fin 4 → M.Domain := fun i => [a,ω,f,g].get i
  have vh : ∀ i, HC (v i) := Fin.cases aH (Fin.cases wH (Fin.cases fH (Fin.cases gH (fun i => i.elim0))))
  unfold hc_name_guard
  refine (kh_delta0_truth_l Z.1 E trans _ _ (fn0_delta_l ..) v vh wH).trans ?_
  exact (fn0_sat_l Z.1 ⟨v,fun _ => ω⟩ (.bound 1) (.bound 1) .newest).trans
    ⟨fun h => (real.2 a).mpr (fn0_function_l (ZF.modelsKP Z) h),
      fun h => fn0_of_function_l (ZF.modelsKP Z) ((real.2 a).mp h)⟩ |>.trans Iff.rfl

include Z in
theorem hc_name_edge_truth {ω R f g E P : M.Domain} {HC : M.Domain → Prop}
    (trans : ∀ x, HC x → ∀ y, M.mem y x → HC y)
    (real : Baire_d I ω R) (cover : ∀ a, M.mem a R → HC a)
    (wH : HC ω) (fH : HC f) (gH : HC g)
    (read : ∀ a b, Rd_entry_d a b P ↔
      M.mem a R ∧ M.mem b R ∧ ∃ c, GhCodePair ω f g a b c ∧ M.mem c E)
    (a b : M.Domain) (aR : M.mem a R) (bR : M.mem b R) :
    Kh_truth_d E HC hc_name_edge (fun i => [a,b,ω,f,g].get i) ↔ Rd_entry_d a b P := by
  let v : Fin 5 → M.Domain := fun i => [a,b,ω,f,g].get i
  have vh : ∀ i, HC (v i) := Fin.cases (cover a aR) (Fin.cases (cover b bR)
    (Fin.cases wH (Fin.cases fH (Fin.cases gH (fun i => i.elim0)))))
  have core (c : M.Domain) (cH : HC c) :
      Kh_truth_d E HC
        (Kh_form_m.of_formula_l (ghCodePair_m (.bound 3) (.bound 4) (.bound 5) (.bound 1)
          (.bound 2) .newest) (ghCodePair_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl))
        (Fin.cases c v) ↔ GhCodePair ω f g a b c :=
    (kh_delta0_truth_l Z.1 E trans _ _ (ghCodePair_delta ..) (Fin.cases c v)
      (Fin.cases cH vh) wH).trans (ghCodePair_sat_l Z.1 ⟨Fin.cases c v,fun _ => ω⟩
        (.bound 3) (.bound 4) (.bound 5) (.bound 1) (.bound 2) .newest)
  simp only [hc_name_edge,Kh_truth_d]
  refine ⟨fun ⟨c,cH,h,cE⟩ => (read _ _).mpr ⟨aR,bR,c,(core c cH).mp h,cE⟩,fun e => ?_⟩
  obtain ⟨_,_,c,pair,cE⟩ := (read _ _).mp e
  have cR := (real.2 c).mpr (fn0_function_l (ZF.modelsKP Z) pair.1)
  exact ⟨c,cover c cR,(core c (cover c cR)).mpr pair,cE⟩

set_option maxHeartbeats 1500000 in
/-- The actual fixed Jensen-ready sentence is one HC query about the
real membership column, not a quantification over transitive models
in HC. The same interpreter works for the fixed unique OD formula. -/
theorem hc_name_query_truth {ω R f g E P : M.Domain} {HC : M.Domain → Prop}
    (trans : ∀ x, HC x → ∀ y, M.mem y x → HC y)
    (real : Baire_d I ω R) (cover : ∀ a, M.mem a R → HC a)
    (wH : HC ω) (fH : HC f) (gH : HC g)
    (read : ∀ a b, Rd_entry_d a b P ↔
      M.mem a R ∧ M.mem b R ∧ ∃ c, GhCodePair ω f g a b c ∧ M.mem c E)
    (hne : ∃ a, M.mem a R) {n m}
    (φ : Formula 1 n) (cl : φ.FreeClosed) (σ : Fin 3 → Fin m) (t : Fin n → Fin m)
    (v : Fin m → M.Domain) (hσ : ∀ i, v (σ i) = [ω,f,g].get i)
    (ρ : Env (smdl_structure_l I (R := P) hne) n)
    (ht : ∀ i, v (t i) = (ρ.bound i).val) :
    Kh_truth_d E HC (hc_raw_formula hc_name_guard hc_name_edge φ cl σ t) v ↔
      Formula.satisfies ρ φ := by
  refine hc_raw_formula_truth (A := E) (HC := HC) (D := R) (P := P)
    (dom := hc_name_guard) (edge := hc_name_edge) (args := fun i : Fin 3 => [ω,f,g].get i)
    cover ?_ ?_ Z hne φ cl σ t v hσ ρ ht
  · intro a ha
    have eq : Fin.cases a (fun i : Fin 3 => [ω,f,g].get i) = (fun i : Fin 4 => [a,ω,f,g].get i) :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))
    rw [eq]
    exact hc_name_guard_truth Z trans real wH fH gH a ha
  · intro a b ha hb
    have eq : Fin.cases a (Fin.cases b (fun i : Fin 3 => [ω,f,g].get i)) =
        (fun i : Fin 5 => [a,b,ω,f,g].get i) :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))))
    rw [eq]
    exact hc_name_edge_truth Z trans real cover wH fH gH read a b ha hb

/-- The ordinal witness may be any of the raw names in the new
model. It is existentially quantified in the HC query; it is not
assumed to lie in the smaller model beforehand. -/
noncomputable def gh_raw_od_m (φ : Formula 1 2) : Formula 1 1 :=
  .existsE (.conj ((KP.ord0_m (.newest : Term 1)).bind (fun _ => .newest))
    (.forallE (.iff (φ.bind (fun i => .bound i.castSucc))
      (Formula.extensionalEq .newest (.bound 2)))))

theorem gh_raw_od_closed (φ : Formula 1 2) (cl : φ.FreeClosed) :
    (gh_raw_od_m φ).FreeClosed :=
  ⟨(Definitional.Formula.freeClosed_bind_iff_of_closed _ (fun _ => rfl) _).mpr (KP.ord0_m_freeClosed _ rfl),
    (Definitional.Formula.freeClosed_bind_iff_of_closed _ (fun _ => rfl) _).mpr cl,
    Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))⟩

theorem gh_raw_od_model_truth (L : Structure.{u}) (x : L.Domain)
    (φ : Formula 1 2) (cl : φ.FreeClosed) :
    Formula.satisfies (⟨fun _ => x,fun _ => x⟩ : Env L 1) (gh_raw_od_m φ) ↔
      ∃ q : L.Domain,
        Formula.satisfies (⟨fun _ => q,fun _ => q⟩ : Env L 1) (KP.ord0_m .newest) ∧
        ∀ y : L.Domain, Formula.satisfies (⟨Fin.cases y (fun _ => q),fun _ => q⟩ : Env L 2) φ ↔
          L.SameMembers y x := by
  let ρ : Env L 1 := ⟨fun _ => x,fun _ => x⟩
  have oq (q : L.Domain) :
      Formula.satisfies (ρ.push q) ((KP.ord0_m (.newest : Term 1)).bind (fun _ => .newest)) ↔
      Formula.satisfies (⟨fun _ => q,fun _ => q⟩ : Env L 1) (KP.ord0_m .newest) := by
    let τ : Env L 1 := ⟨fun _ => q,fun _ => q⟩
    have eq : (Definitional.Env.substitute (ρ.push q) (fun _ : Fin 1 => .newest)).bound = τ.bound := rfl
    exact (Formula.satisfies_bind (ρ.push q) (fun _ => .newest) (KP.ord0_m (.newest : Term 1))).trans
      (Formula.closed_env_l _ (KP.ord0_m_freeClosed _ rfl) eq)
  simp only [gh_raw_od_m,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    Formula.satisfies_forall_iff,Formula.satisfies_iff_iff,Formula.satisfies_extensionalEq_iff]
  refine exists_congr fun q => and_congr (oq q) (forall_congr' fun y => ?_)
  let v : Env L 2 := ⟨Fin.cases y (fun _ => q),fun _ => q⟩
  have eq : (Definitional.Env.substitute ((ρ.push q).push y) (fun i : Fin 2 => .bound i.castSucc)).bound = v.bound :=
    funext (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))
  have read := (Formula.satisfies_bind ((ρ.push q).push y) (fun i => .bound i.castSucc) φ).trans
    (Formula.closed_env_l φ cl eq)
  exact iff_congr read Iff.rfl

theorem gh_raw_od_truth {D P : M.Domain} (hne : ∃ a, M.mem a D)
    (x : (smdl_structure_l I (R := P) hne).Domain) (φ : Formula 1 2) (cl : φ.FreeClosed) :
    let L := smdl_structure_l I (R := P) hne
    Formula.satisfies (⟨fun _ => x,fun _ => x⟩ : Env L 1) (gh_raw_od_m φ) ↔
      ∃ q : L.Domain,
        Formula.satisfies (⟨fun _ => q,fun _ => q⟩ : Env L 1) (KP.ord0_m .newest) ∧
        ∀ y : L.Domain, Formula.satisfies (⟨Fin.cases y (fun _ => q),fun _ => q⟩ : Env L 2) φ ↔
          L.SameMembers y x :=
  gh_raw_od_model_truth _ x φ cl

theorem rawDefinedAt_iff_some_hc_sentence {D P : M.Domain} (hne : ∃ a, M.mem a D)
    (x : (smdl_structure_l I (R := P) hne).Domain) :
    let L := smdl_structure_l I (R := P) hne
    RawDefinedAt Z (P := P) hne x ↔ ∃ φ : Formula 1 2, φ.FreeClosed ∧
      Formula.satisfies (⟨fun _ => x,fun _ => x⟩ : Env L 1) (gh_raw_od_m φ) := by
  constructor
  · rintro ⟨q,oq,φ,cl,h⟩
    exact ⟨φ,cl,(gh_raw_od_truth Z hne x φ cl).mpr ⟨q,oq,h⟩⟩
  · rintro ⟨φ,cl,h⟩
    obtain ⟨q,oq,hq⟩ := (gh_raw_od_truth Z hne x φ cl).mp h
    exact ⟨q,oq,φ,cl,hq⟩

/-- In either model, the membership relation is read from its own
set-of-reals trace, with its own actual Baire set and HC domain. -/
structure GhNameQueryData where
  ω : M.Domain
  R : M.Domain
  f : M.Domain
  g : M.Domain
  E : M.Domain
  P : M.Domain
  HC : M.Domain → Prop
  real : Baire_d I ω R
  hne : ∃ a, M.mem a R
  trans : ∀ x, HC x → ∀ y, M.mem y x → HC y
  cover : ∀ a, M.mem a R → HC a
  wH : HC ω
  fH : HC f
  gH : HC g
  read : ∀ a b, Rd_entry_d a b P ↔
    M.mem a R ∧ M.mem b R ∧ ∃ c, GhCodePair ω f g a b c ∧ M.mem c E

noncomputable def GhNameQueryData.raw {Z : M.Models ZF} (p : GhNameQueryData Z) : Structure.{u} :=
  smdl_structure_l I (R := p.P) p.hne

private theorem gh_read1 (p : GhNameQueryData Z) (a : (p.raw).Domain)
    (φ : Formula 1 1) (cl : φ.FreeClosed) :
    Kh_truth_d p.E p.HC
      (hc_raw_formula hc_name_guard hc_name_edge φ cl (fun i => i.succ) (fun _ => 0))
      (fun i : Fin 4 => [a.val,p.ω,p.f,p.g].get i) ↔
      Formula.satisfies (⟨fun _ => a, fun _ => a⟩ : Env p.raw 1) φ := by
  refine hc_name_query_truth Z p.trans p.real p.cover p.wH p.fH p.gH p.read p.hne φ cl
    (fun i => i.succ) (fun _ => 0) (fun i : Fin 4 => [a.val,p.ω,p.f,p.g].get i) ?_
    (⟨fun _ => a,fun _ => a⟩ : Env p.raw 1) (fun _ => rfl)
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))

section Down
universe v
variable {N : Structure.{v}} (W : N.Models ZF)
variable (p : GhNameQueryData W) (q : GhNameQueryData Z)
    (e : N.Domain → M.Domain)
    (wo : e p.ω = q.ω) (f0 : e p.f = q.f) (g0 : e p.g = q.g)
    (elem : ∀ {n} (φ : Kh_form_m n) (v : Fin n → N.Domain), (∀ i, p.HC (v i)) →
      (Kh_truth_d p.E p.HC φ v ↔ Kh_truth_d q.E q.HC φ (e ∘ v)))

include wo f0 g0 elem in
theorem hc_name_query_down {a : (p.raw).Domain} {b : (q.raw).Domain}
    (hb : e a.val = b.val) (φ : Formula 1 1) (cl : φ.FreeClosed) :
    Formula.satisfies (⟨fun _ => a,fun _ => a⟩ : Env p.raw 1) φ ↔
      Formula.satisfies (⟨fun _ => b,fun _ => b⟩ : Env q.raw 1) φ := by
  let v : Fin 4 → N.Domain := fun i => [a.val,p.ω,p.f,p.g].get i
  have hs : ∀ i, p.HC (v i) := Fin.cases (p.cover a.val a.property)
    (Fin.cases p.wH (Fin.cases p.fH (Fin.cases p.gH (fun i => i.elim0))))
  have eq : e ∘ v = (fun i : Fin 4 => [b.val,q.ω,q.f,q.g].get i) :=
    funext (Fin.cases hb (Fin.cases wo (Fin.cases f0 (Fin.cases g0 (fun i => i.elim0)))))
  have h := elem (hc_raw_formula hc_name_guard hc_name_edge φ cl
    (fun i => i.succ) (fun _ => 0)) v hs
  rw [eq] at h
  exact (gh_read1 W p a φ cl).symm.trans (h.trans (gh_read1 Z q b φ cl))

include wo f0 g0 elem in
/-- With HC preservation supplied, the two exact raw facts needed by
the Jensen decoder descend. The real x and seed have specified
names; the ordinal that uniquely defines x need not be shared. -/
theorem hc_jensen_ready_and_od_down
    {s x : (p.raw).Domain} {s' x' : (q.raw).Domain}
    (hs : e s.val = s'.val) (hx : e x.val = x'.val)
    (ready : Formula.satisfies (⟨fun _ => s',fun _ => s'⟩ : Env q.raw 1) (jensenReady_m .newest))
    (od : RawDefinedAt Z (P := q.P) q.hne x') :
    Formula.satisfies (⟨fun _ => s,fun _ => s⟩ : Env p.raw 1) (jensenReady_m .newest) ∧
      RawDefinedAt W (P := p.P) p.hne x := by
  refine ⟨(hc_name_query_down Z W p q e wo f0 g0 elem hs _ (jensenReady_m_freeClosed _ rfl)).mpr ready,?_⟩
  obtain ⟨φ,cl,raw⟩ := (rawDefinedAt_iff_some_hc_sentence Z q.hne x').mp od
  exact (rawDefinedAt_iff_some_hc_sentence W p.hne x).mpr
    ⟨φ,cl,(hc_name_query_down Z W p q e wo f0 g0 elem hx _ (gh_raw_od_closed φ cl)).mpr raw⟩

end Down

#print axioms hc_name_edges
#print axioms hc_name_query_truth
#print axioms rawDefinedAt_iff_some_hc_sentence
#print axioms hc_name_query_down
#print axioms hc_jensen_ready_and_od_down
end UltimateL.Intro.RankMarker

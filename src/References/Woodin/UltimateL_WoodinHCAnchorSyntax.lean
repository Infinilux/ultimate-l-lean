import UltimateL_WoodinHCPackedAnchor
import YesMetaZFC.SetTheory.Pmax.Parameter.HCExternalImage

/-! The actual existential HC test for an omega-chart. The quantified
name sequence is one real, and it is chosen again in the smaller
HC model rather than identified with the source sequence. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Descriptive Internal Pmax
open UltimateL.Sealing LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

private noncomputable def hc_anchor_imp {n} (a b : Kh_form_m n) : Kh_form_m n :=
  .neg (.conj a (.neg b))

private theorem hc_anchor_imp_read {E : M.Domain} {HC : M.Domain → Prop} {n}
    (a b : Kh_form_m n) (v : Fin n → M.Domain) :
    Kh_truth_d E HC (hc_anchor_imp a b) v ↔
      (Kh_truth_d E HC a v → Kh_truth_d E HC b v) := by
  simp only [hc_anchor_imp,Kh_truth_d]
  exact ⟨fun h a => Classical.byContradiction fun b => h ⟨a,b⟩,fun h c => c.2 (h c.1)⟩

private noncomputable def hc_anchor_iff {n} (a b : Kh_form_m n) : Kh_form_m n :=
  .conj (hc_anchor_imp a b) (hc_anchor_imp b a)

private theorem hc_anchor_iff_read {E : M.Domain} {HC : M.Domain → Prop} {n}
    (a b : Kh_form_m n) (v : Fin n → M.Domain) :
    Kh_truth_d E HC (hc_anchor_iff a b) v ↔
      (Kh_truth_d E HC a v ↔ Kh_truth_d E HC b v) := by
  simp only [hc_anchor_iff,Kh_truth_d,hc_anchor_imp_read]
  exact iff_iff_implies_and_implies.symm

private noncomputable def hc_anchor_all {n} (a : Kh_form_m (n+1)) : Kh_form_m n :=
  .neg (.existsE (.neg a))

private theorem hc_anchor_all_read {E : M.Domain} {HC : M.Domain → Prop} {n}
    (a : Kh_form_m (n+1)) (v : Fin n → M.Domain) :
    Kh_truth_d E HC (hc_anchor_all a) v ↔
      ∀ x, HC x → Kh_truth_d E HC a (Fin.cases x v) := by
  simp only [hc_anchor_all,Kh_truth_d]
  exact ⟨fun h x hx => Classical.byContradiction (fun no => h ⟨x,hx,no⟩),
    fun h ⟨x,hx,no⟩ => no (h x hx)⟩

private noncomputable def hc_anchor_edge_slots {n} (a b w f g : Fin n) : Kh_form_m n :=
  kh_rename_m hc_name_edge (fun k => [a,b,w,f,g].get k)

private noncomputable def hc_anchor_row_slots {n} (w f g c i a : Fin n) : Kh_form_m n :=
  kh_rename_m hc_packed_row_m (fun k => [w,f,g,c,i,a].get k)

private noncomputable def hc_anchor_eq_slots {n} (a b w f g : Fin n) : Kh_form_m n :=
  kh_rename_m hc_name_same (fun k => [a,b,w,f,g].get k)

private noncomputable def hc_anchor_real_slot {n} (w a : Fin n) : Kh_form_m n :=
  kh_rename_m hc_name_guard (fun k => [a,w,w,w].get k)

private noncomputable def hc_anchor_entry {n} (a b c : Fin n) : Kh_form_m n :=
  kh_rename_m
    (Kh_form_m.of_formula_l (rd_entry0_m (.bound (0 : Fin 3)) (.bound 1) (.bound 2))
      (rd_entry0_m_freeClosed _ _ _ rfl rfl rfl))
    (fun k => [a,b,c].get k)

private theorem hc_anchor_edge_read (p : GhNameQueryData Z) {n} (v : Fin n → M.Domain)
    (a b w f g : Fin n) (wo : v w = p.ω) (fo : v f = p.f) (go : v g = p.g)
    (aR : M.mem (v a) p.R) (bR : M.mem (v b) p.R) :
    Kh_truth_d p.E p.HC (hc_anchor_edge_slots a b w f g) v ↔
      Rd_entry_d (v a) (v b) p.P := by
  have eq : v ∘ (fun k : Fin 5 => [a,b,w,f,g].get k) =
      (fun k : Fin 5 => [v a,v b,p.ω,p.f,p.g].get k) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases wo (Fin.cases fo (Fin.cases go (fun k => k.elim0))))))
  exact (kh_rename_truth_l hc_name_edge _ v).trans ((Iff.of_eq (congrArg _ eq)).trans
    (hc_name_edge_truth Z p.trans p.real p.cover p.wH p.fH p.gH p.read _ _ aR bR))

private theorem hc_anchor_row_read (p : GhNameQueryData Z) {n} (v : Fin n → M.Domain)
    (w f g c i a : Fin n) (wo : v w = p.ω) (fo : v f = p.f) (go : v g = p.g)
    (cH : p.HC (v c)) (iH : p.HC (v i)) (aH : p.HC (v a)) :
    Kh_truth_d p.E p.HC (hc_anchor_row_slots w f g c i a) v ↔
      GhPackedRow p.ω p.f p.g (v c) (v i) (v a) := by
  have eq : v ∘ (fun k : Fin 6 => [w,f,g,c,i,a].get k) =
      (fun k : Fin 6 => [p.ω,p.f,p.g,v c,v i,v a].get k) :=
    funext (Fin.cases wo (Fin.cases fo (Fin.cases go (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (fun k => k.elim0)))))))
  exact (kh_rename_truth_l hc_packed_row_m _ v).trans ((Iff.of_eq (congrArg _ eq)).trans
    (hc_packed_row_truth Z p cH iH aH))

private theorem hc_anchor_eq_read (p : GhNameQueryData Z) {n} (v : Fin n → M.Domain)
    (a b w f g : Fin n) (wo : v w = p.ω) (fo : v f = p.f) (go : v g = p.g)
    (aR : M.mem (v a) p.R) (bR : M.mem (v b) p.R) :
    Kh_truth_d p.E p.HC (hc_anchor_eq_slots a b w f g) v ↔
      GhPredEq p.R p.P (v a) (v b) := by
  have eq : v ∘ (fun k : Fin 5 => [a,b,w,f,g].get k) =
      (fun k : Fin 5 => [v a,v b,p.ω,p.f,p.g].get k) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases wo (Fin.cases fo (Fin.cases go (fun k => k.elim0))))))
  exact (kh_rename_truth_l hc_name_same _ v).trans ((Iff.of_eq (congrArg _ eq)).trans
    (hc_name_same_truth Z p aR bR))

private theorem hc_anchor_real_read (p : GhNameQueryData Z) {n} (v : Fin n → M.Domain)
    (w a : Fin n) (wo : v w = p.ω) (aH : p.HC (v a)) :
    Kh_truth_d p.E p.HC (hc_anchor_real_slot w a) v ↔ M.mem (v a) p.R := by
  have eq : v ∘ (fun k : Fin 4 => [a,w,w,w].get k) =
      (fun k : Fin 4 => [v a,p.ω,p.ω,p.ω].get k) :=
    funext (Fin.cases rfl (Fin.cases wo (Fin.cases wo (Fin.cases wo (fun k => k.elim0)))))
  exact (kh_rename_truth_l hc_name_guard _ v).trans ((Iff.of_eq (congrArg _ eq)).trans
    (hc_name_guard_truth Z p.trans p.real p.wH p.wH p.wH (v a) aH))

private theorem hc_anchor_entry_read (p : GhNameQueryData Z) {n} (v : Fin n → M.Domain)
    (a b c : Fin n) (aH : p.HC (v a)) (bH : p.HC (v b)) (cH : p.HC (v c)) :
    Kh_truth_d p.E p.HC (hc_anchor_entry a b c) v ↔ Rd_entry_d (v a) (v b) (v c) := by
  let φ : Formula 1 3 := rd_entry0_m (.bound 0) (.bound 1) (.bound 2)
  let v' : Fin 3 → M.Domain := v ∘ (fun k : Fin 3 => [a,b,c].get k)
  have own : ∀ k, p.HC (v' k) := Fin.cases aH (Fin.cases bH (Fin.cases cH (fun k => k.elim0)))
  exact (kh_rename_truth_l _ _ v).trans ((kh_delta0_truth_l Z.1 p.E p.trans φ _
    (rd_entry0_delta_l ..) v' own p.wH).trans
    (rd_entry0_sat_l Z.1 ⟨v',fun _ => p.ω⟩ (.bound 0) (.bound 1) (.bound 2)))

/-- Parameter slots are ω, f, g, the HC ground enumeration, and the
single packed real chart of raw names. Bound slots are i, j, s, t, a, b. -/
noncomputable def hc_anchor_atoms_m : Kh_form_m 5 :=
  hc_anchor_all (hc_anchor_all (hc_anchor_all (hc_anchor_all (hc_anchor_all (hc_anchor_all
    (hc_anchor_imp
      (.conj (.member 0 6) (.conj (.member 1 6)
        (.conj (hc_anchor_entry 0 2 9) (.conj (hc_anchor_entry 1 3 9)
          (.conj (hc_anchor_row_slots 6 7 8 10 0 4) (hc_anchor_row_slots 6 7 8 10 1 5))))))
      (hc_anchor_iff (hc_anchor_edge_slots 4 5 6 7 8) (.member 2 3))))))))

/-- For a raw b below the i-th named point, some chart row is
predecessor-equivalent to b. -/
noncomputable def hc_anchor_exhaust_m : Kh_form_m 5 :=
  hc_anchor_all (hc_anchor_all (hc_anchor_all
    (hc_anchor_imp
      (.conj (.member 0 3) (.conj (hc_anchor_row_slots 3 4 5 7 0 1)
        (.conj (hc_anchor_real_slot 3 2) (hc_anchor_edge_slots 2 1 3 4 5))))
      (.existsE (.existsE (.conj (.member 0 5) (.conj (hc_anchor_row_slots 5 6 7 9 0 1)
        (hc_anchor_eq_slots 1 4 5 6 7))))))))

noncomputable def hc_some_anchor_m : Kh_form_m 4 :=
  .existsE (.conj (hc_anchor_real_slot 1 0)
    (kh_rename_m (.conj hc_anchor_atoms_m hc_anchor_exhaust_m)
      (fun i => [1,2,3,4,0].get i)))

private theorem hc_anchor_output (p : GhNameQueryData Z) {H i s : M.Domain}
    (hH : p.HC H) (is : Rd_entry_d i s H) : p.HC s := by
  obtain ⟨z,pair,zH⟩ := is
  obtain ⟨v,vz,sv⟩ := (kpair_union_l M pair s).mpr (.inr rfl)
  exact p.trans v (p.trans z (p.trans H hH z zH) v vz) s sv

private theorem hc_anchor_row_real (p : GhNameQueryData Z) {c i a : M.Domain}
    (r : GhPackedRow p.ω p.f p.g c i a) : M.mem a p.R :=
  (p.real.2 a).mpr (fn0_function_l (ZF.modelsKP Z) r.1)

theorem hc_anchor_atoms_read (p : GhNameQueryData Z) {H c : M.Domain}
    (hH : p.HC H) (cH : p.HC c) :
    Kh_truth_d p.E p.HC hc_anchor_atoms_m (fun i => [p.ω,p.f,p.g,H,c].get i) ↔
      ∀ i j s t a b, M.mem i p.ω → M.mem j p.ω →
        Rd_entry_d i s H → Rd_entry_d j t H →
        GhPackedRow p.ω p.f p.g c i a → GhPackedRow p.ω p.f p.g c j b →
        (Rd_entry_d a b p.P ↔ M.mem s t) := by
  let v₀ : Fin 5 → M.Domain := fun i => [p.ω,p.f,p.g,H,c].get i
  have atPairs (i j s t a b : M.Domain)
      (iH : p.HC i) (jH : p.HC j) (sH : p.HC s) (tH : p.HC t) (aH : p.HC a) (bH : p.HC b) :
      let v := Fin.cases i (Fin.cases j (Fin.cases s (Fin.cases t (Fin.cases a (Fin.cases b v₀)))))
      (M.mem i p.ω ∧ M.mem j p.ω ∧
        Kh_truth_d p.E p.HC (hc_anchor_entry 0 2 9) v ∧
        Kh_truth_d p.E p.HC (hc_anchor_entry 1 3 9) v ∧
        Kh_truth_d p.E p.HC (hc_anchor_row_slots 6 7 8 10 0 4) v ∧
        Kh_truth_d p.E p.HC (hc_anchor_row_slots 6 7 8 10 1 5) v) ↔
      (M.mem i p.ω ∧ M.mem j p.ω ∧ Rd_entry_d i s H ∧ Rd_entry_d j t H ∧
        GhPackedRow p.ω p.f p.g c i a ∧ GhPackedRow p.ω p.f p.g c j b) :=
    and_congr Iff.rfl (and_congr Iff.rfl
      (and_congr (hc_anchor_entry_read Z p _ 0 2 9 iH sH hH)
        (and_congr (hc_anchor_entry_read Z p _ 1 3 9 jH tH hH)
          (and_congr (hc_anchor_row_read Z p _ 6 7 8 10 0 4 rfl rfl rfl cH iH aH)
            (hc_anchor_row_read Z p _ 6 7 8 10 1 5 rfl rfl rfl cH jH bH)))))
  change Kh_truth_d p.E p.HC hc_anchor_atoms_m v₀ ↔ _
  simp only [hc_anchor_atoms_m,hc_anchor_all_read,hc_anchor_imp_read,hc_anchor_iff_read,Kh_truth_d]
  constructor
  · intro h i j s t a b iw jw is jt ra rb
    have iH := p.trans _ p.wH _ iw
    have jH := p.trans _ p.wH _ jw
    have sH := hc_anchor_output Z p hH is
    have tH := hc_anchor_output Z p hH jt
    have aR := hc_anchor_row_real Z p ra
    have bR := hc_anchor_row_real Z p rb
    have aH := p.cover _ aR
    have bH := p.cover _ bR
    have law := h b bH a aH t tH s sH j jH i iH
      ((atPairs i j s t a b iH jH sH tH aH bH).mpr ⟨iw,jw,is,jt,ra,rb⟩)
    exact (hc_anchor_edge_read Z p _ 4 5 6 7 8 rfl rfl rfl aR bR).symm.trans law
  · intro h b bH a aH t tH s sH j jH i iH fact
    obtain ⟨iw,jw,is,jt,ra,rb⟩ := (atPairs i j s t a b iH jH sH tH aH bH).mp fact
    exact (hc_anchor_edge_read Z p _ 4 5 6 7 8 rfl rfl rfl
      (hc_anchor_row_real Z p ra) (hc_anchor_row_real Z p rb)).trans
      (h i j s t a b iw jw is jt ra rb)

theorem hc_anchor_exhaust_read (p : GhNameQueryData Z) {H c : M.Domain} (cH : p.HC c) :
    Kh_truth_d p.E p.HC hc_anchor_exhaust_m (fun i => [p.ω,p.f,p.g,H,c].get i) ↔
      ∀ i a b, M.mem i p.ω → GhPackedRow p.ω p.f p.g c i a →
        M.mem b p.R → Rd_entry_d b a p.P →
          ∃ j d, M.mem j p.ω ∧ GhPackedRow p.ω p.f p.g c j d ∧ GhPredEq p.R p.P d b := by
  let v₀ : Fin 5 → M.Domain := fun i => [p.ω,p.f,p.g,H,c].get i
  have atRead (i a b : M.Domain) (iH : p.HC i) (aH : p.HC a) (bH : p.HC b) :
      let v := Fin.cases i (Fin.cases a (Fin.cases b v₀))
      (M.mem i p.ω ∧ Kh_truth_d p.E p.HC (hc_anchor_row_slots 3 4 5 7 0 1) v ∧
        Kh_truth_d p.E p.HC (hc_anchor_real_slot 3 2) v ∧
        Kh_truth_d p.E p.HC (hc_anchor_edge_slots 2 1 3 4 5) v) ↔
      (M.mem i p.ω ∧ GhPackedRow p.ω p.f p.g c i a ∧ M.mem b p.R ∧ Rd_entry_d b a p.P) := by
    intro v
    refine and_congr Iff.rfl ?_
    refine (and_congr_right fun h =>
      and_congr (hc_anchor_real_read Z p v 3 2 rfl bH) Iff.rfl).trans ?_
    refine (and_congr_left fun h => hc_anchor_row_read Z p v 3 4 5 7 0 1 rfl rfl rfl cH iH aH).trans ?_
    refine and_congr_right fun aRow => and_congr_right fun bR =>
      hc_anchor_edge_read Z p v 2 1 3 4 5 rfl rfl rfl bR (hc_anchor_row_real Z p aRow)
  have outRead (i a b j d : M.Domain) (jH : p.HC j) (dH : p.HC d) (bR : M.mem b p.R) :
      let v := Fin.cases j (Fin.cases d (Fin.cases i (Fin.cases a (Fin.cases b v₀))))
      (M.mem j p.ω ∧ Kh_truth_d p.E p.HC (hc_anchor_row_slots 5 6 7 9 0 1) v ∧
        Kh_truth_d p.E p.HC (hc_anchor_eq_slots 1 4 5 6 7) v) ↔
      (M.mem j p.ω ∧ GhPackedRow p.ω p.f p.g c j d ∧ GhPredEq p.R p.P d b) := by
    intro v
    refine and_congr Iff.rfl ((and_congr_left fun _ =>
      hc_anchor_row_read Z p v 5 6 7 9 0 1 rfl rfl rfl cH jH dH).trans
      (and_congr_right fun row =>
        hc_anchor_eq_read Z p v 1 4 5 6 7 rfl rfl rfl (hc_anchor_row_real Z p row) bR))
  change Kh_truth_d p.E p.HC hc_anchor_exhaust_m v₀ ↔ _
  simp only [hc_anchor_exhaust_m,hc_anchor_all_read,hc_anchor_imp_read,Kh_truth_d]
  constructor
  · intro h i a b iw ra bR ba
    have iH := p.trans _ p.wH _ iw
    have aH := p.cover _ (hc_anchor_row_real Z p ra)
    have bH := p.cover _ bR
    obtain ⟨d,dH,j,jH,hd⟩ := h b bH a aH i iH
      ((atRead i a b iH aH bH).mpr ⟨iw,ra,bR,ba⟩)
    obtain ⟨jw,row,eq⟩ := (outRead i a b j d jH dH bR).mp hd
    exact ⟨j,d,jw,row,eq⟩
  · intro h b bH a aH i iH raw
    obtain ⟨iw,ra,bR,ba⟩ := (atRead i a b iH aH bH).mp raw
    obtain ⟨j,d,jw,row,eq⟩ := h i a b iw ra bR ba
    have jH := p.trans _ p.wH _ jw
    have dH := p.cover _ (hc_anchor_row_real Z p row)
    exact ⟨d,dH,j,jH,(outRead i a b j d jH dH bR).mpr ⟨jw,row,eq⟩⟩

/-- The single existential HC formula means precisely that a
matching native chart exists. The input H is the known HC-graph of
the enumeration of the literal ground transitive cover. -/
theorem hc_some_anchor_truth (p : GhNameQueryData Z) {T H : M.Domain}
    (hH : p.HC H) (hF : M.IsSetFunctionFromTo I H p.ω T)
    (hO : M.IsSetSurjectiveOnto I H p.ω T)
    (idx : Kc_index_d I p.ω p.f p.g) :
    Kh_truth_d p.E p.HC hc_some_anchor_m (fun i => [p.ω,p.f,p.g,H].get i) ↔
      ∃ C, GhCountedChart Z p.ω p.R p.P T H C := by
  let v₀ : Fin 4 → M.Domain := fun i => [p.ω,p.f,p.g,H].get i
  have re (c : M.Domain) (cH : p.HC c) :
      Kh_truth_d p.E p.HC (hc_anchor_real_slot 1 0) (Fin.cases c v₀) ↔ M.mem c p.R :=
    hc_anchor_real_read Z p (fun k => Fin.cases c v₀ k) 1 0 rfl (by exact cH)
  have conjRead (c : M.Domain) :
      Kh_truth_d p.E p.HC
        (kh_rename_m (.conj hc_anchor_atoms_m hc_anchor_exhaust_m) (fun i => [1,2,3,4,0].get i))
        (Fin.cases c v₀) ↔
          Kh_truth_d p.E p.HC hc_anchor_atoms_m (fun i => [p.ω,p.f,p.g,H,c].get i) ∧
          Kh_truth_d p.E p.HC hc_anchor_exhaust_m (fun i => [p.ω,p.f,p.g,H,c].get i) := by
    have eq : (Fin.cases c v₀) ∘ (fun i : Fin 5 => [1,2,3,4,0].get i) =
        (fun i : Fin 5 => [p.ω,p.f,p.g,H,c].get i) :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))))
    refine (kh_rename_truth_l _ _ _).trans ?_
    rw [eq]
    rfl
  change Kh_truth_d p.E p.HC hc_some_anchor_m v₀ ↔ _
  simp only [hc_some_anchor_m,Kh_truth_d]
  constructor
  · rintro ⟨c,cH,hR,raw⟩
    have cR := (re c cH).mp hR
    obtain ⟨C,cF,read⟩ := gh_decode_packed_chart Z p.real idx
      (fn0_of_function_l (ZF.modelsKP Z) ((p.real.2 c).mp cR))
    obtain ⟨hr,he⟩ := (conjRead c).mp raw
    have atoms := (hc_anchor_atoms_read Z p hH cH).mp hr
    have exhaust := (hc_anchor_exhaust_read Z (H := H) p cH).mp he
    refine ⟨C,hF,hO,cF,?_,?_⟩
    · intro i j a b s t is jt ia jb
      obtain ⟨iw,ra⟩ := (read i a).mp ia
      obtain ⟨jw,rb⟩ := (read j b).mp jb
      exact atoms i j s t a b iw jw is jt ra rb
    · intro i a b ia bR ba
      obtain ⟨iw,ra⟩ := (read i a).mp ia
      obtain ⟨j,d,jw,row,eq⟩ := exhaust i a b iw ra bR ba
      exact ⟨j,d,(read j d).mpr ⟨jw,row⟩,eq⟩
  · rintro ⟨C,m⟩
    obtain ⟨c,cR,read⟩ := gh_encode_packed_chart Z p.real idx m.names
    have cH := p.cover _ cR
    refine ⟨c,cH,(re c cH).mpr cR,(conjRead c).mpr ⟨?_,?_⟩⟩
    · apply (hc_anchor_atoms_read Z p hH cH).mpr
      intro i j s t a b iw jw is jt ra rb
      exact m.atoms i j a b s t is jt ((read i a).mpr ⟨iw,ra⟩) ((read j b).mpr ⟨jw,rb⟩)
    · apply (hc_anchor_exhaust_read Z (H := H) p cH).mpr
      intro i a b iw ra bR ba
      obtain ⟨j,d,jd,eq⟩ := m.exhaust i a b ((read i a).mpr ⟨iw,ra⟩) bR ba
      obtain ⟨jw,row⟩ := (read j d).mp jd
      exact ⟨j,d,jw,row,eq⟩

section Down
universe v
variable {N : Structure.{v}} {W : N.Models ZF}
variable {p : GhNameQueryData W} {q : GhNameQueryData Z}
variable {e : FullMap N M} (c : GhHcComparison p q e)
include c

/-- The chart real itself is chosen existentially via HC preservation.
In particular no chart of raw names is required to belong to HOD in
advance; only the actual countable ground enumeration is shared. -/
theorem hc_anchor_countable_chart_down {T H : N.Domain} {Y F : M.Domain}
    (hH : p.HC H) (hH' : q.HC (e.map H))
    (hF : N.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP W)) H p.ω T)
    (hO : N.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP W)) H p.ω T)
    (tr : N.TransitiveSet T)
    (idx : Kc_index_d (kp_pair_l (ZF.modelsKP W)) p.ω p.f p.g)
    (choice : Rcc_d I q.ω q.R)
    (upperContains : M.MemberSubset (e.map T) Y)
    (wf : Wc_map_d q.R q.P Y F)
    (edge : ∀ a b x y, Rd_entry_d a x F → Rd_entry_d b y F →
      (Rd_entry_d a b q.P ↔ M.mem x y)) :
    ∃ C, GhCountedChart W p.ω p.R p.P T H C := by
  have idx' : Kc_index_d I q.ω q.f q.g :=
    c.omega ▸ c.fst ▸ c.snd ▸ idx.image_l W Z e.map e.inj e.full p.real.1
  have up : M.IsSetFunctionFromTo I (e.map H) q.ω (e.map T) := c.omega ▸
    (image_function_l (hEN := Z.1) (hPN := KP.exists_pair (ZF.modelsKP Z)) e.map e.inj e.full hF)
  have onto : M.IsSetSurjectiveOnto I (e.map H) q.ω (e.map T) := by
    intro y hy
    obtain ⟨t,ht,rfl⟩ := (e.full T y).mp hy
    obtain ⟨i,iw,hit⟩ := hO t ht
    exact ⟨e.map i,c.omega ▸ e.mem.mpr iw,
      (image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1 i t H).mp hit⟩
  obtain ⟨C,chart,_⟩ := gh_counted_chart_in_source Z choice
    (image_transitive_l e.map e.full tr) upperContains up onto wf edge
  have out := (hc_some_anchor_truth Z q hH' up onto idx').mpr ⟨C,chart⟩
  let v : Fin 4 → N.Domain := fun i => [p.ω,p.f,p.g,H].get i
  have good : ∀ i, p.HC (v i) :=
    Fin.cases p.wH (Fin.cases p.fH (Fin.cases p.gH (Fin.cases hH (fun i => i.elim0))))
  have eq : e.map ∘ v = (fun i : Fin 4 => [q.ω,q.f,q.g,e.map H].get i) :=
    funext (Fin.cases c.omega (Fin.cases c.fst (Fin.cases c.snd (Fin.cases rfl (fun i => i.elim0)))))
  have comp := c.elem hc_some_anchor_m v good
  rw [eq] at comp
  exact (hc_some_anchor_truth W p hH hF hO idx).mp (comp.mpr out)

end Down

#print axioms hc_some_anchor_truth
#print axioms hc_anchor_countable_chart_down
end UltimateL.Intro.RankMarker

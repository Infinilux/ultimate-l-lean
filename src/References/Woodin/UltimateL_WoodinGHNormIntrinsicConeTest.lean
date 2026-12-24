import UltimateL_WoodinGHNormPackedLanesRead
import UltimateL_WoodinGHNormMainCheck
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

private def coHead {k} : Fin (k+1) → Fin (k+2) := Fin.cases 0 (fun i=>i.succ.succ)
private def coOrigin {k} : Fin (k+2) → Fin (k+3) :=
  Fin.cases 0 (Fin.cases 2 (fun i=>i.succ.succ.succ))
private def coTarget {k} : Fin (k+2) → Fin (k+3) :=
  Fin.cases 0 (Fin.cases 1 (fun i=>i.succ.succ.succ))
private def coSwap {k} : Fin (k+2) → Fin (k+2) :=
  Fin.cases 1 (Fin.cases 0 (fun i=>i.succ.succ))

/-- n,c at the front; a name agrees on *all* literal real inputs
with the signed pullback given by c. -/
private noncomputable def normConeMatches {k} (query literal : Rt_form_m (k+2)) : Rt_form_m (k+2) :=
  .forallR (ghNormIff (kc_rt_rename_m query coOrigin) (kc_rt_rename_m literal coTarget))

private noncomputable def coImp {n} (a b : Rt_form_m n) : Rt_form_m n := .neg (.conj a (.neg b))
private theorem co_imp_eval {n} (A R : M.Domain) (a b : Rt_form_m n) (v : Fin n → M.Domain) :
    Rt_truth_d A R (coImp a b) v ↔ (Rt_truth_d A R a v → Rt_truth_d A R b v) :=
  ⟨fun h y=>Classical.byContradiction fun n=>h ⟨y,n⟩,fun h z=>z.2 (h z.1)⟩

/-- Exact coverage in both directions. Three independent existential
choices of names, one for each reduction, are not a global selector. -/
noncomputable def ghNormCoversCone {k} (good inside : Rt_form_m (k+1))
    (query literal : Rt_form_m (k+2)) : Rt_form_m k :=
  .conj (.forallR (coImp good (.existsR (.conj (kc_rt_rename_m inside coHead) (normConeMatches query literal)))))
    (.forallR (coImp inside (.existsR (.conj (kc_rt_rename_m good coHead)
      (kc_rt_rename_m (normConeMatches query literal) coSwap)))))

private theorem co_syntax {k} (O R : M.Domain) (v : Fin k → M.Domain) (good inside : Rt_form_m (k+1))
    (query literal : Rt_form_m (k+2)) :
    let ok c := Rt_truth_d O R good (Fin.cases c v)
    let nm n := Rt_truth_d O R inside (Fin.cases n v)
    let agree n c := ∀ z, M.mem z R →
      (Rt_truth_d O R query (Fin.cases z (Fin.cases c v)) ↔
       Rt_truth_d O R literal (Fin.cases z (Fin.cases n v)))
    Rt_truth_d O R (ghNormCoversCone good inside query literal) v ↔
      (∀ c, M.mem c R → ok c → ∃ n, M.mem n R ∧ nm n ∧ agree n c) ∧
      (∀ n, M.mem n R → nm n → ∃ c, M.mem c R ∧ ok c ∧ agree n c) := by
  dsimp only
  have head d a (φ : Rt_form_m (k+1)) : Rt_truth_d O R (kc_rt_rename_m φ coHead) (Fin.cases d (Fin.cases a v)) ↔
      Rt_truth_d O R φ (Fin.cases d v) := by
    exact (kc_rt_rename_truth_l ..).trans (Iff.of_eq (congrArg (Rt_truth_d O R φ) (funext (Fin.cases rfl (fun _=>rfl)))))
  have mat n c : Rt_truth_d O R (normConeMatches query literal) (Fin.cases n (Fin.cases c v)) ↔
      ∀ z, M.mem z R → (Rt_truth_d O R query (Fin.cases z (Fin.cases c v)) ↔
       Rt_truth_d O R literal (Fin.cases z (Fin.cases n v))) := by
    apply forall_congr'
    intro z
    apply forall_congr'
    intro _
    refine (gh_norm_iff ..).trans (iff_congr ?_ ?_)
    · exact (kc_rt_rename_truth_l ..).trans (Iff.of_eq (congrArg (Rt_truth_d O R query)
        (funext (Fin.cases rfl (Fin.cases rfl (fun _=>rfl))))))
    · exact (kc_rt_rename_truth_l ..).trans (Iff.of_eq (congrArg (Rt_truth_d O R literal)
        (funext (Fin.cases rfl (Fin.cases rfl (fun _=>rfl))))))
  refine and_congr (forall_congr' fun c=>forall_congr' fun (_ : M.mem c R)=>?_ )
    (forall_congr' fun n=>forall_congr' fun (_ : M.mem n R)=>?_ )
  · refine (co_imp_eval ..).trans (imp_congr_right fun _=>exists_congr fun n=>and_congr_right fun _=>?_ )
    exact and_congr (head n c inside) (mat n c)
  · refine (co_imp_eval ..).trans (imp_congr_right fun _=>exists_congr fun c=>and_congr_right fun _=>?_ )
    have swap : (Fin.cases c (Fin.cases n v) : Fin (k+2) → M.Domain) ∘ coSwap = Fin.cases n (Fin.cases c v) :=
      funext (Fin.cases rfl (Fin.cases rfl (fun _=>rfl)))
    exact and_congr (head c n good) ((kc_rt_rename_truth_l ..).trans
      ((Iff.of_eq (congrArg (Rt_truth_d O R (normConeMatches query literal)) swap)).trans (mat n c)))

/-- Finite checking over names and real codes guarantees equality with
the entire signed Wadge cone in the ambient universe. Names are required
for every signed preimage, not only the ones already visible in T. -/
theorem gh_norm_covers_cone_exact {k} {b : Basis M} {R f g B P T G O : M.Domain}
    (basis : b.Valid Z R) (idx : Kc_index_d J b.w f g) (v : Fin k → M.Domain)
    (good inside : Rt_form_m (k+1)) (query literal : Rt_form_m (k+2))
    (fn : M.IsSetFunctionFromTo J G R T) (onto : M.IsSetSurjectiveOnto J G R T)
    (tr : M.TransitiveSet T) (pt : M.mem P T) (fam : ∀ Y, M.mem Y P → M.MemberSubset Y R)
    (valid : ∀ c, M.mem c R → (Rt_truth_d O R good (Fin.cases c v) ↔ ∃ Y, GhNormSignedCodeCell (b:=b) R f g B c Y))
    (asked : ∀ c Y, GhNormSignedCodeCell (b:=b) R f g B c Y → ∀ z, M.mem z R →
      (Rt_truth_d O R query (Fin.cases z (Fin.cases c v)) ↔ M.mem z Y))
    (memP : ∀ n N, M.mem n R → Rd_entry_d n N G →
      (Rt_truth_d O R inside (Fin.cases n v) ↔ M.mem N P))
    (memN : ∀ n N, M.mem n R → Rd_entry_d n N G → ∀ z, M.mem z R →
      (Rt_truth_d O R literal (Fin.cases z (Fin.cases n v)) ↔ M.mem z N)) :
    Rt_truth_d O R (ghNormCoversCone good inside query literal) v ↔ GhNormSeedDownset Z R b.T B P := by
  refine (co_syntax O R v good inside query literal).trans ?_
  have fit {c Y n N} (cell : GhNormSignedCodeCell (b:=b) R f g B c Y)
      (nr : M.mem n R) (nN : Rd_entry_d n N G) (np : M.mem N P) :
      (∀ z, M.mem z R → (Rt_truth_d O R query (Fin.cases z (Fin.cases c v)) ↔
        Rt_truth_d O R literal (Fin.cases z (Fin.cases n v)))) ↔ Y=N := by
    have sr := gh_norm_signed_cell_subset cell
    constructor
    · intro h
      apply Z.1.eq_of_same_members
      intro z
      by_cases zr : M.mem z R
      · exact (asked c Y cell z zr).symm.trans ((h z zr).trans (memN n N nr nN z zr))
      · exact iff_of_false (fun zy=>zr (sr z zy)) (fun zn=>zr (fam N np z zn))
    · rintro rfl z zr
      exact (asked c Y cell z zr).trans (memN n Y nr nN z zr).symm
  constructor
  · rintro ⟨coverage,only⟩ Y
    constructor
    · intro yp
      obtain ⟨n,nr,nY⟩ := onto Y (tr P pt Y yp)
      obtain ⟨c,cr,ok,eq⟩ := only n nr ((memP n Y nr nY).mpr yp)
      obtain ⟨V,cell⟩ := (valid c cr).mp ok
      have veq := (fit cell nr nY yp).mp eq
      exact ⟨fam Y yp,veq ▸ gh_norm_signed_code_cell_sound Z cell⟩
    · rintro ⟨_,red⟩
      obtain ⟨c,cell⟩ := gh_norm_signed_code_cell_complete Z basis idx red
      obtain ⟨n,nr,ni,eq⟩ := coverage c cell.1 ((valid c cell.1).mpr ⟨Y,cell⟩)
      obtain ⟨N,_,nN⟩ := fn.2.2 n nr
      have np := (memP n N nr nN).mp ni
      exact (fit cell nr nN np).mp eq ▸ np
  · intro down
    constructor
    · intro c cr ok
      obtain ⟨Y,cell⟩ := (valid c cr).mp ok
      have yp := (down Y).mpr ⟨gh_norm_signed_cell_subset cell,gh_norm_signed_code_cell_sound Z cell⟩
      obtain ⟨n,nr,nY⟩ := onto Y (tr P pt Y yp)
      exact ⟨n,nr,(memP n Y nr nY).mpr yp,(fit cell nr nY yp).mpr rfl⟩
    · intro n nr ni
      obtain ⟨Y,_,nY⟩ := fn.2.2 n nr
      have yp := (memP n Y nr nY).mp ni
      obtain ⟨c,cell⟩ := gh_norm_signed_code_cell_complete Z basis idx ((down Y).mp yp).2
      exact ⟨c,cell.1,(valid c cell.1).mpr ⟨Y,cell⟩,(fit cell nr nY yp).mpr rfl⟩

#print axioms gh_norm_covers_cone_exact
end UltimateL.Intro.RankMarker
import YesMetaZFC.SetTheory.Stationary.CountableSharpWoodin
import YesMetaZFC.Model.SetTheory.Reflection.RankSkolem
import YesMetaZFC.SetTheory.CumulativeFunction

/-! # Truth in the lifted target on internal programs

For each program, the image of its row names indexes sections of a
single predicate. The argument only needs assignments belonging to the
target, provided that single-coordinate updates exist there. In particular
the target need not contain all externally available sequences.
-/
namespace UltimateL.Sealing.InternalRows
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

variable {w X Y R S j U E K n F : M.Domain}

/-- The name of row r in the lifted program. -/
def Row (M : Structure.{u}) (F j r p : M.Domain) : Prop :=
  ∃ q, KPair_d M q F r ∧ Rd_entry_d q p j

/-- Compositional clauses indexed by the original program. -/
structure Clauses (Z : M.Models ZF) (w Y S j U K n F : M.Domain) : Prop where
  names : ∀ r, M.mem r n → ∃ p, Row M F j r p
  update : ∀ f, M.mem f Y → M.mem f K → ∀ i, M.mem i w → ∀ x, M.mem x Y →
    ∃ g, M.mem g Y ∧ Senv_update_d (kp_pair_l (ZF.modelsKP Z)) f i x g
  rel : ∀ r c i k p f x y, M.mem r n → Rd_entry_d r c F →
    Sop_d (kp_pair_l (ZF.modelsKP Z)) 0 c i k → Row M F j r p →
    M.mem f Y → M.mem f K → Rd_entry_d i x f → Rd_entry_d k y f →
    (Rd_entry_d p f U ↔ Rd_entry_d x y S)
  equal : ∀ r c i k p f x y, M.mem r n → Rd_entry_d r c F →
    Sop_d (kp_pair_l (ZF.modelsKP Z)) 1 c i k → Row M F j r p →
    M.mem f Y → M.mem f K → Rd_entry_d i x f → Rd_entry_d k y f →
    (Rd_entry_d p f U ↔ x = y)
  nor : ∀ r c i k p a b f, M.mem r n → Rd_entry_d r c F →
    Sop_d (kp_pair_l (ZF.modelsKP Z)) 2 c i k → Row M F j r p →
    Row M F j i a → Row M F j k b → M.mem f Y → M.mem f K →
    (Rd_entry_d p f U ↔ ¬ (Rd_entry_d a f U ∨ Rd_entry_d b f U))
  some : ∀ r c i k p b f, M.mem r n → Rd_entry_d r c F →
    Sop_d (kp_pair_l (ZF.modelsKP Z)) 3 c i k → Row M F j r p →
    Row M F j k b → M.mem f Y → M.mem f K →
    (Rd_entry_d p f U ↔ ∃ x g, M.mem x Y ∧ M.mem g Y ∧
      Senv_update_d (kp_pair_l (ZF.modelsKP Z)) f i x g ∧ Rd_entry_d b g U)

theorem Clauses.correct (prog : Sfm_d I w n F) (env : M.IsFunctionSpace I K w Y)
    (laws : Clauses Z w Y S j U K n F) {r} (hr : M.mem r n) :
    ∀ q p, KPair_d M q F r → Rd_entry_d q p j → ∀ f, M.mem f Y → M.mem f K →
      (Rd_entry_d p f U ↔ Ssat_d I Y S K F n r f) := by
  obtain ⟨H,hH⟩ := seval_exists_l I Z Y S K F prog.2.1.1
  obtainₛ bad,read := ⟪t ∈ r | ¬ (∀ q p, kpair0_sat_l(q,F,t) → rd_entry0_sat_l(q,p,j) →
    ∀ f ∈ Y, f ∈ K → (rd_entry0_sat_l(p,f,U) ↔ ssat_sat_l(Y,S,K,F,n,t,f)))⟫
  let P (t : M.Domain) := ∀ q p, KPair_d M q F t → Rd_entry_d q p j →
    ∀ f, M.mem f Y → M.mem f K → (Rd_entry_d p f U ↔ Ssat_d I Y S K F n t f)
  refine (prog.2.1.1.mem hr).inductionWithin P ⟨bad,read⟩ ?_
  intro t _ bound ih q p hq hp f fy fk
  have tn := bound.elim (fun e => e.symm ▸ hr) (fun tr => prog.2.1.1.transitive _ hr _ tr)
  have name : Row M F j t p := ⟨q,hq,hp⟩
  have child d (dt : M.mem d t) := laws.names d (prog.2.1.1.transitive _ tn _ dt)
  obtain ⟨c,tc⟩ := (prog.2.1.2.2 t).mp tn
  rcases prog.2.2 t c tc with ⟨i,k,h,hi,hk⟩ | ⟨i,k,h,hi,hk⟩ |
    ⟨i,k,h,hi,hk⟩ | ⟨i,k,h,hi,hk⟩
  · obtain ⟨x,_,ix⟩ := ((env f).mp fk).2.2 i hi
    obtain ⟨y,_,ky⟩ := ((env f).mp fk).2.2 k hk
    exact (laws.rel t c i k p f x y tn tc h name fy fk ix ky).trans
      (ssat_rel_l I Z prog hH tc h env fk ix ky).symm
  · obtain ⟨x,_,ix⟩ := ((env f).mp fk).2.2 i hi
    obtain ⟨y,_,ky⟩ := ((env f).mp fk).2.2 k hk
    exact (laws.equal t c i k p f x y tn tc h name fy fk ix ky).trans
      (ssat_eq_l I Z prog hH tc h env fk ix ky).symm
  · obtain ⟨a,u,hu,ua⟩ := child i hi
    obtain ⟨b,v,hv,vb⟩ := child k hk
    exact (laws.nor t c i k p a b f tn tc h name ⟨u,hu,ua⟩ ⟨v,hv,vb⟩ fy fk).trans
      ((not_congr (or_congr (ih i hi u a hu ua f fy fk) (ih k hk v b hv vb f fy fk))).trans
        (ssat_nor_l I Z prog hH tc h fk).symm)
  · obtain ⟨b,v,hv,vb⟩ := child k hk
    rw [laws.some t c i k p b f tn tc h name ⟨v,hv,vb⟩ fy fk,ssat_exists_l I Z prog hH tc h fk]
    constructor
    · rintro ⟨x,g,xy,gy,up,hg⟩
      have gk := (env g).mpr (up.function_l I ((env f).mp fk) hi xy)
      exact ⟨x,g,xy,up,(ih k hk v b hv vb g gy gk).mp hg⟩
    · rintro ⟨x,g,xy,up,hg⟩
      obtain ⟨g',gy,up'⟩ := laws.update f fy fk i hi x xy
      obtain rfl := senv_update_unique_l I Z.1 up' up
      have gk := (env _).mpr (up.function_l I ((env f).mp fk) hi xy)
      exact ⟨x,_,xy,gy,up,(ih k hk v b hv vb _ gy gk).mpr hg⟩

end UltimateL.Sealing.InternalRows

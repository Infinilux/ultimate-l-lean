import UltimateL_WoodinIssue30SameSquare
/-!
# Issue 30: collect a label from the actual possible digits

Each observation uses only check names for w,S,h,ξ,d,i. The base
of the check names and the condition returned by the truth lemma
may differ. Their actual common extension is kept in the record.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


open Relative

set_predicate Issue30Digit / issue30Digit_m (w S h ξ d i) in M using Z :=
  ⟪∃ y, Issue30AtRank(w,S,h,ξ,y) ∧ entry_sat_l(d,i,y)⟫

noncomputable def issue30DigitSchema : UnarySchema 5 :=
  ⟨Definitional.ClosedFormula.of_open
    (issue30Digit_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest)
    (issue30Digit_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl)⟩

theorem issue30_digit_denote (w S h ξ d i : M.Domain) :
    issue30DigitSchema.denote (issue30Args w S h ξ d) i ↔ Issue30Digit Z w S h ξ d i := by
  simp only [issue30DigitSchema,schema_eval,issue30Digit_sat_l Z Z.1]
  rfl

set_predicate Issue30CanDigit / issue30CanDigit_m (P R w S h ξ d i) in M using (Extensional M) :=
  ⟪∃ r ∈ P, ∃ p ∈ P, ∃ q ∈ P, entry_sat_l(r,p,R) ∧ entry_sat_l(r,q,R) ∧
    ∃ a b c x y z, check_sat_l(p,i,a) ∧ check_sat_l(p,w,b) ∧ check_sat_l(p,S,c) ∧
      check_sat_l(p,h,x) ∧ check_sat_l(p,ξ,y) ∧ check_sat_l(p,d,z) ∧
      force_closed_read_l[⟨issue30DigitSchema.code.erase,issue30DigitSchema.code.closed⟩]
        (rowₛ[a,b,c,x,y,z] ,P,R,P,q,q)⟫

section
variable {P R w S h ξ d i : M.Domain} (O : Cond_order_d M P R P)
  {G : M.Domain → Prop} (g : Generic_d M P R P G)
local notation "E" => extension_l M Z P R P G

theorem issue30_digit_possible
    (k : M.Domain → (E).Domain) (kg : ∀ a, Gval_d M P R P G a (k a))
    (hit : Issue30Digit (preserves_zf_l O Z g) (k w) (k S) (k h) (k ξ) (k d) (k i)) :
    Issue30CanDigit (M:=M) P R w S h ξ d i := by
  obtain ⟨p,gp⟩ := g.inhabited
  obtain ⟨j,check,_,_⟩ := check_map_l O Z g gp
  have eq : j = k := funext fun a => (gval_check_map_l O Z g gp j check _ _).mp (kg a)
  subst j
  let args := (issue30Args w S h ξ d).push i
  let vals := (issue30Args (k w) (k S) (k h) (k ξ) (k d)).push (k i)
  obtain ⟨η,names,_⟩ := check_env_l Z (g.proper p gp).1 args.bound
  have hv : ∀ l, Qval_d M P R P G (η.bound l) (vals.bound l) :=
    Fin.cases (check _ _ (names 0)) (Fin.cases (check _ _ (names 1))
      (Fin.cases (check _ _ (names 2)) (Fin.cases (check _ _ (names 3))
        (Fin.cases (check _ _ (names 4)) (Fin.cases (check _ _ (names 5))
          (fun u => u.elim0))))))
  obtain ⟨q,gq,force⟩ := (forcing_closed_truth_l Z O g _ issue30DigitSchema.code.closed η vals hv).mpr
    ((UnarySchema.denote_iff _ _ _).mp ((issue30_digit_denote _ _ _ _ _ _ _).mpr hit))
  obtain ⟨r,gr,rp,rq⟩ := g.directed p q gp gq
  refine ⟨r,(g.proper r gr).1,p,(g.proper p gp).1,q,(g.proper q gq).1,rp,rq,
    η.bound 0,η.bound 1,η.bound 2,η.bound 3,η.bound 4,η.bound 5,
    names 0,names 1,names 2,names 3,names 4,names 5,?_⟩
  apply (forces_env_l Z.1 _ issue30DigitSchema.code.closed _ _ _ q).mp force
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
    (Fin.cases rfl (Fin.cases rfl (fun u => u.elim0))))))

theorem issue30_digit_witness (can : Issue30CanDigit (M:=M) P R w S h ξ d i) :
    ∃ r, M.mem r P ∧ ∀ K : M.Domain → Prop, ∀ l : Generic_d M P R P K, K r →
      let W := extension_l M Z P R P K
      ∀ e : M.Domain → W.Domain, (∀ a, Gval_d M P R P K a (e a)) →
        Issue30Digit (preserves_zf_l O Z l) (e w) (e S) (e h) (e ξ) (e d) (e i) := by
  obtain ⟨r,rp,p,hp,q,hq,pr,qr,a,b,c,x,y,z,ci,cw,cs,ch,cx,cd,force⟩ := can
  refine ⟨r,rp,?_⟩
  intro K l kr W e eg
  have kp := l.upward r p kr hp pr
  have kq := l.upward r q kr hq qr
  obtain ⟨j,check,_,_⟩ := check_map_l O Z l kp
  have eq : j = e := funext fun m => (gval_check_map_l O Z l kp j check _ _).mp (eg m)
  subst j
  apply (issue30_digit_denote _ _ _ _ _ _ _).mp
  apply (UnarySchema.denote_iff _ _ _).mpr
  refine (forcing_closed_truth_l Z O l _ issue30DigitSchema.code.closed _ _ ?_).mp ⟨q,kq,force⟩
  exact Fin.cases (check _ _ ci) (Fin.cases (check _ _ cw) (Fin.cases (check _ _ cs)
    (Fin.cases (check _ _ ch) (Fin.cases (check _ _ cx) (Fin.cases (check _ _ cd)
      (fun u => u.elim0))))))

end

#print axioms issue30_digit_possible
#print axioms issue30_digit_witness
end UltimateL.Intro.WeakCollapse

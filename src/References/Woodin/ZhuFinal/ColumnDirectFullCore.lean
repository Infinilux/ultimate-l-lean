import ColumnDirectWitnessTruth
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project
inductive VpFullCore : Nat→Type
  | atom {n} (p:Formula 1 n) (de:p.IsDelta0) (cl:p.FreeClosed):VpFullCore n
  | neg {n}:VpFullCore n→VpFullCore n
  | conj {n}:VpFullCore n→VpFullCore n→VpFullCore n
  | ex {n}:VpFullCore (n+1)→VpFullCore n

def VpFullCore.form {n}:VpFullCore n→Formula 1 n
  | .atom p _ _=>p
  | .neg p=>.neg p.form
  | .conj p q=>.conj p.form q.form
  | .ex p=>.existsE p.form

theorem VpFullCore.closed {n} (p:VpFullCore n):p.form.FreeClosed:=by
  induction p with
  | atom p de cl=>exact cl
  | neg p ih=>exact ih
  | conj p q ih iq=>exact ⟨ih,iq⟩
  | ex p ih=>exact ih

theorem vp_full_core_conversion {n} (p:Formula 1 n) (cl:p.FreeClosed):
    ∃q:VpFullCore n,∀{M:Structure.{0}} (ρ:Env M n),Formula.satisfies ρ p↔Formula.satisfies ρ q.form:=by
  induction p with
  | truth=>exact ⟨.atom .truth .truth cl,fun _=>Iff.rfl⟩
  | falsum=>exact ⟨.atom .falsum .falsum cl,fun _=>Iff.rfl⟩
  | mem l r=>exact ⟨.atom (.mem l r) (.mem _ _) cl,fun _=>Iff.rfl⟩
  | atom a ha ts=>exact ⟨.atom (.atom a ha ts) (.atom _ _ _) cl,fun _=>Iff.rfl⟩
  | neg p ih =>
    obtain ⟨q,qr⟩ := ih cl
    exact ⟨.neg q,fun ρ=>(Formula.satisfies_neg_iff _ _).trans ((not_congr (qr ρ)).trans (Formula.satisfies_neg_iff _ _).symm)⟩
  | conj p r ih ir =>
    obtain ⟨q,qr⟩ := ih cl.1
    obtain ⟨s,sr⟩ := ir cl.2
    exact ⟨.conj q s,fun ρ=>(Formula.satisfies_conj_iff _ _ _).trans ((and_congr (qr ρ) (sr ρ)).trans (Formula.satisfies_conj_iff _ _ _).symm)⟩
  | disj p r ih ir =>
    obtain ⟨q,qr⟩ := ih cl.1
    obtain ⟨s,sr⟩ := ir cl.2
    refine ⟨.neg (.conj (.neg q) (.neg s)),fun ρ=>?_⟩
    simp only [VpFullCore.form,Formula.satisfies_disj_iff,Formula.satisfies_neg_iff,Formula.satisfies_conj_iff,qr ρ,sr ρ]
    by_cases a : Formula.satisfies ρ q.form <;> by_cases b : Formula.satisfies ρ s.form <;> simp [a,b]
  | imp p r ih ir =>
    obtain ⟨q,qr⟩ := ih cl.1
    obtain ⟨s,sr⟩ := ir cl.2
    refine ⟨.neg (.conj q (.neg s)),fun ρ=>?_⟩
    simp only [VpFullCore.form,Formula.satisfies_imp_iff,Formula.satisfies_neg_iff,Formula.satisfies_conj_iff,qr ρ,sr ρ]
    by_cases a : Formula.satisfies ρ q.form <;> by_cases b : Formula.satisfies ρ s.form <;> simp [a,b]
  | iff p r ih ir =>
    obtain ⟨q,qr⟩ := ih cl.1
    obtain ⟨s,sr⟩ := ir cl.2
    refine ⟨.conj (.neg (.conj q (.neg s))) (.neg (.conj s (.neg q))),fun ρ=>?_⟩
    simp only [VpFullCore.form,Formula.satisfies_iff_iff,Formula.satisfies_neg_iff,Formula.satisfies_conj_iff,qr ρ,sr ρ]
    by_cases a : Formula.satisfies ρ q.form <;> by_cases b : Formula.satisfies ρ s.form <;> simp [a,b]

  | existsE p ih=>
    obtain ⟨q,qr⟩:=ih cl
    exact ⟨.ex q,fun ρ=>(Formula.satisfies_exists_iff _ _).trans ((exists_congr fun y=>qr (ρ.push y)).trans (Formula.satisfies_exists_iff _ _).symm)⟩
  | forallE p ih=>
    obtain ⟨q,qr⟩:=ih cl
    refine ⟨.neg (.ex (.neg q)),fun ρ=>?_⟩
    simp only [VpFullCore.form,Formula.satisfies_forall_iff,Formula.satisfies_neg_iff,Formula.satisfies_exists_iff]
    exact ⟨fun h ⟨y,no⟩=>no ((qr (ρ.push y)).mp (h y)),fun h y=>(qr (ρ.push y)).mpr (Classical.byContradiction fun no=>h ⟨y,no⟩)⟩

#print axioms vp_full_core_conversion
end UltimateL.RouteCol


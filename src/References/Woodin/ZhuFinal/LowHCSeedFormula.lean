import LowHCSeed

namespace UltimateL.RouteUniform
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.RouteCol
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

noncomputable def hcSeedBase : Formula 1 4 :=
  .conj (pair0_m .newest (.bound 1) (.bound 2))
    (.conj (Formula.isTransitive (.bound 3)) (.mem .newest (.bound 3)))
noncomputable def hcSeedBad : Formula 1 5 :=
  .conj (Formula.isTransitive .newest)
    (.conj (.mem (.bound 1) .newest) (.neg (Formula.subset (.bound 4) .newest)))

theorem hcSeedBase_closed : hcSeedBase.FreeClosed :=
  ⟨pair0_m_freeClosed _ _ _ rfl rfl rfl,by decide,by decide⟩
theorem hcSeedBad_closed : hcSeedBad.FreeClosed := by decide

theorem hcSeedBase_delta : hcSeedBase.IsDelta0 :=
  .conj (pair0_delta_l ..) (.conj (.forallMem _ (.forallMem _ (.mem _ _))) (.mem _ _))
theorem hcSeedBad_delta : hcSeedBad.IsDelta0 :=
  .conj (.forallMem _ (.forallMem _ (.mem _ _))) (.conj (.mem _ _) (.neg (.atom ..)))

noncomputable def hcSeedFormula : Kh_form_m 3 :=
  .existsE (.conj (Kh_form_m.of_formula_l hcSeedBase hcSeedBase_closed)
    (.neg (.existsE (Kh_form_m.of_formula_l hcSeedBad hcSeedBad_closed))))

include Z in
theorem hcSeedFormula_read {w z a b S : M.Domain} (hw:M.IsOmega w)
    (ac:Kh_counted_d w a) (bc:Kh_counted_d w b) (sc:Kh_counted_d w S) :
    Kh_truth_d z (Kh_counted_d w) hcSeedFormula (fun i=>[a,b,S].get i) ↔ Seed (M:=M) a b S := by
  let v : Fin 3→M.Domain := fun i=>[a,b,S].get i
  have vh : ∀ i,Kh_counted_d w (v i) :=
    Fin.cases ac (Fin.cases bc (Fin.cases sc (fun i=>i.elim0)))
  have base p (pc:Kh_counted_d w p) : Kh_truth_d z (Kh_counted_d w)
      (Kh_form_m.of_formula_l hcSeedBase hcSeedBase_closed) (Fin.cases p v) ↔
      Pair_d M p a b ∧ M.TransitiveSet S ∧ M.mem p S := by
    refine (kh_delta0_truth_l Z.1 z gh_hc_trans hcSeedBase hcSeedBase_closed
      hcSeedBase_delta (Fin.cases p v) (Fin.cases pc vh) sc).trans ?_
    simp only [hcSeedBase,Formula.satisfies_conj_iff,Formula.satisfies_isTransitive_iff,
      Formula.satisfies_mem_iff,pair0_sat_l Z.1]
    rfl
  have bad p (pc:Kh_counted_d w p) T (tc:Kh_counted_d w T) : Kh_truth_d z (Kh_counted_d w)
      (Kh_form_m.of_formula_l hcSeedBad hcSeedBad_closed) (Fin.cases T (Fin.cases p v)) ↔
      M.TransitiveSet T ∧ M.mem p T ∧ ¬ M.MemberSubset S T := by
    refine (kh_delta0_truth_l Z.1 z gh_hc_trans hcSeedBad hcSeedBad_closed
      hcSeedBad_delta (Fin.cases T (Fin.cases p v)) (Fin.cases tc (Fin.cases pc vh)) sc).trans ?_
    simp only [hcSeedBad,Formula.satisfies_conj_iff,Formula.satisfies_isTransitive_iff,
      Formula.satisfies_mem_iff,Formula.satisfies_neg_iff,Formula.satisfies_subset_iff]
    rfl
  change (∃ p,Kh_counted_d w p ∧Kh_truth_d z (Kh_counted_d w)
    (Kh_form_m.of_formula_l hcSeedBase hcSeedBase_closed) (Fin.cases p v) ∧
    ¬ ∃ T,Kh_counted_d w T ∧Kh_truth_d z (Kh_counted_d w)
      (Kh_form_m.of_formula_l hcSeedBad hcSeedBad_closed) (Fin.cases T (Fin.cases p v))) ↔ _
  constructor
  · rintro ⟨p,pc,yes,no⟩
    obtain ⟨pa,st,ps⟩ := (base p pc).mp yes
    refine ⟨p,pa,st,ps,?_⟩
    intro T tt pt x xs
    apply Classical.byContradiction
    intro nt
    obtain ⟨U,ur⟩ := KP.intersection_exists_d K S T
    have ut : M.TransitiveSet U := fun c cu d dc=>(ur d).mpr
      ⟨st c ((ur c).mp cu).1 d dc,tt c ((ur c).mp cu).2 d dc⟩
    obtain ⟨V,h,vt,sv,hf,hi⟩ := sc
    have uc : Kh_counted_d w U := gh_counted_subset Z hw vt
      ⟨h,fn0_function_l K hf,fun a b i ai bi=>hi a (hf.bound_l ai).1 b (hf.bound_l bi).1 i (hf.bound_l ai).2 ai bi⟩
      (fun a au=>vt S sv a ((ur a).mp au).1)
    exact no ⟨U,uc,(bad p pc U uc).mpr ⟨ut,(ur p).mpr ⟨ps,pt⟩,
      fun sub=>nt ((ur x).mp (sub x xs)).2⟩⟩
  · rintro ⟨p,pa,st,ps,min⟩
    have pc:=gh_hc_trans S sc p ps
    refine ⟨p,pc,(base p pc).mpr ⟨pa,st,ps⟩,?_⟩
    rintro ⟨T,tc,fail⟩
    obtain ⟨tt,pt,no⟩ := (bad p pc T tc).mp fail
    exact no (min T tt pt)

#print axioms hcSeedFormula_read
end UltimateL.RouteUniform

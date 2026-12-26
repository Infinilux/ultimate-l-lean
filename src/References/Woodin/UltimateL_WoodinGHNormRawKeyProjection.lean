import UltimateL_WoodinGHNormRawShapeSyntax
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

theorem gh_norm_shape_inhabits_raw {m} {w R I x f g H T L G : M.Domain}
    {ns : Fin 10 → Fin m} {v : Fin m → M.Domain} {o : Fin 10 → M.Domain}
    (real : Baire_d J w R) (hr : M.MemberSubset H R) (vr : ∀ i, M.mem (v (ns i)) R)
    (eval : Rt_form_m 4) (a : GhNormNamedShape (M:=M) w R f g H T L G ns v o)
    (cone : GhNormSeedDownset Z R I (o 1) (o 2)) (pass : GhNormAdmittedPass Z eval w R I x f g H) :
    GhNormActualRaw Z eval w R I x f g H (o 1) (o 4) (o 6) := by
  obtain ⟨lane,chart,vals,full,core,tag⟩ := a
  rw [full] at core
  have genu := gh_norm_chart_core_frame Z real hr cone core
  obtain ⟨_,_,_,_,_,_,_,cert,ba,entry⟩ := core
  obtain ⟨m,mr,mp,read⟩ := tag
  have tags : GhNormChartTags (M:=M) w R f g H L G (o 5) (o 6) :=
    ⟨v (ns 6),vr _,v (ns 5),vr _,m,mr,mp,vals 6,vals 5,lane.2,fun u ur =>
      (show (∀ j, M.mem j u ↔ M.mem j m) ↔ u=m from
        ⟨Z.1.eq_of_same_members u m,fun h=>h ▸ fun _=>Iff.rfl⟩).trans (read u ur)⟩
  obtain ⟨_,_,Q,wc,_⟩ := show GhNormChartBase (M:=M) w R f g T L G from chart
  have inT i := (wc.function.bound_l (vals i)).2
  exact ⟨pass,o 2,o 3,o 5,T,L,G,
    ⟨genu.mainSubset,genu.generatorSubset,cone,genu.seed,genu.level,genu.tagOrdinal,genu.tagInLevel,genu.realsInLevel⟩,
    chart,tags,inT 3,inT 4,o 7,inT 7,o 8,inT 8,o 9,inT 9,cert,ba,entry⟩

/-- All names quantified by the verifier are actual reals: the candidate B,
stage β and tag t are bound objects, not external key parameters. In
particular the two distinguished names agree with H's metadata *as
literal names*, even if the chart has many names for the same object. -/
theorem gh_norm_raw_key_named_iff {b : Basis M} {R x f g H B β t : M.Domain}
    (bs : b.Valid Z R) (hr : M.MemberSubset H R) (eval : Rt_form_m 4) :
    GhNormActualRaw Z eval b.w R b.T x f g H B β t ↔
      GhNormAdmittedPass Z eval b.w R b.T x f g H ∧
      ∃ (n : Fin 10 → M.Domain), ∃ T L G o, (∀ i, M.mem (n i) R) ∧
        GhNormNamedShape (M:=M) b.w R f g H T L G id n o ∧
        o 1=B ∧ o 4=β ∧ o 6=t ∧ GhNormSeedDownset Z R b.T (o 1) (o 2) := by
  constructor
  · intro h
    obtain ⟨T,L,G,P,S,D,A,F,W,chart,tag,cone,core,into⟩ := gh_norm_raw_core_witnesses Z bs eval h
    let o : Fin 10 → M.Domain := fun i=>[R,B,P,S,β,D,t,A,F,W].get i
    obtain ⟨nb,nbr,nd,ndr,m,mr,mp,nbt,ndD,data,mk⟩ := tag
    obtain ⟨lr,_,Q,wc,_⟩ := show GhNormChartBase (M:=M) b.w R f g T L G from chart
    have named i := wc.onto (o i) (into i)
    let n (i : Fin 10) : M.Domain :=
      if i=5 then nd else if i=6 then nb else Classical.choose (named i)
    have nr (i : Fin 10) : M.mem (n i) R := by
      by_cases a : i=5
      · simpa only [n,ite_eq_left a] using ndr
      by_cases z : i=6
      · simpa only [n,ite_eq_right a,ite_eq_left z] using nbr
      simpa only [n,ite_eq_right a,ite_eq_right z] using (Classical.choose_spec (named i)).1
    have values (i : Fin 10) : Rd_entry_d (n i) (o i) G := by
      by_cases a : i=5
      · subst i
        change Rd_entry_d (n 5) D G
        simpa only [n,ite_eq_left rfl] using ndD
      by_cases z : i=6
      · subst i
        change Rd_entry_d (n 6) t G
        unfold n
        rw [ite_eq_right a,ite_eq_left rfl]
        exact nbt
      simpa only [n,ite_eq_right a,ite_eq_right z] using (Classical.choose_spec (named i)).2
    have d5 : n 5=nd := by simp only [n,ite_eq_left rfl]
    have d6 : n 6=nb := by
      have six : (6:Fin 10) ≠5 := by decide
      change (if (6:Fin 10)=5 then _ else if (6:Fin 10)=6 then _ else _)=_
      rw [ite_eq_right six,ite_eq_left rfl]
    have isTag : GhNormPinnedTag (M:=M) b.w R f g H (n 6) (n 5) := by
      rw [d6,d5]
      exact ⟨m,mr,mp,fun u ur=>(show u=m ↔ ∀ j, M.mem j u ↔ M.mem j m from
        ⟨fun e=>e ▸ fun _=>Iff.rfl,Z.1.eq_of_same_members u m⟩).trans (mk u ur)⟩
    exact ⟨h.1,n,T,L,G,o,nr,⟨⟨lr,data⟩,chart,values,rfl,core,isTag⟩,rfl,rfl,rfl,cone⟩
  · rintro ⟨pass,n,T,L,G,o,nr,shape,rfl,rfl,rfl,cone⟩
    exact gh_norm_shape_inhabits_raw Z bs.reals hr nr eval shape cone pass

#print axioms gh_norm_raw_key_named_iff
end UltimateL.Intro.RankMarker
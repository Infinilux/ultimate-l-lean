import RouteAOccupiedCells
import UltimateL_WoodinGHOmegaNameRoutes

namespace UltimateL.RouteA
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

private theorem cd {n} (w f g x y c : Term n) : (UltimateL.Intro.RankMarker.ghCodePair_m w f g x y c).IsDelta0 :=
  .conj (fn0_delta_l ..) (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _
    (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..)
      (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))))))))
private theorem odx {n} (w R f g i a p : Term n) : (ghOmegaExplicit_m w R f g i a p).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (cd ..) (.conj (cd ..) (.conj (.mem _ _) (.forallMem _ (rd_entry0_delta_l ..))))))
private theorem odr {n} (w R f g e i a p : Term n) : (ghOmegaRoute_m w R f g e i a p).IsDelta0 :=
  .disj (odx ..) (.conj (.atom _ _ _) (.conj (.atom _ _ _) (.neg (.existsMem _ (.existsMem _ (odx ..))))))

set_predicate LocalRoutedBlock / localRoutedBlock_m (w R f g e i j F G C c) in M :=
 ⟪∃ a ∈ R, ∃ b ∈ R, GhCodePair(w,f,g,a,b,c) ∧ ∃ p ∈ R, ∃ q ∈ R,
   GhOmegaRoute(w,R,f,g,e,i,a,p) ∧ GhOmegaRoute(w,R,f,g,e,j,b,q) ∧
   ∃ u ∈ C, ∃ v ∈ C, rd_entry0_sat_l(p,u,F) ∧ rd_entry0_sat_l(q,v,G) ∧ u ∈ v⟫

private theorem ld {n} (w R f g e i j F G C c : Term n) : (localRoutedBlock_m w R f g e i j F G C c).IsDelta0 :=
 .existsMem _ (.existsMem _ (.conj (cd ..) (.existsMem _ (.existsMem _ (.conj (odr ..) (.conj (odr ..)
   (.existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.mem _ _)))))))))))

set_predicate RoutedBlock / routedBlock_m (w R f g e i j F G c) in M :=
 ⟪∃ a ∈ R, ∃ b ∈ R, GhCodePair(w,f,g,a,b,c) ∧ ∃ p ∈ R, ∃ q ∈ R,
   GhOmegaRoute(w,R,f,g,e,i,a,p) ∧ GhOmegaRoute(w,R,f,g,e,j,b,q) ∧
   ∃ u v, rd_entry0_sat_l(p,u,F) ∧ rd_entry0_sat_l(q,v,G) ∧ u ∈ v⟫

private theorem output_in {C F p u : M.Domain} (tr : M.TransitiveSet C) (fC : M.mem F C) (pu : Rd_entry_d p u F) :
 M.mem u C := by
 obtain ⟨a,⟨s,t,_,ht,ha⟩,af⟩ := pu
 exact tr t (tr a (tr F fC a af) t ((ha t).mpr (.inr rfl))) u ((ht u).mpr (.inr rfl))

set_option maxHeartbeats 1300000 in
theorem actual_local_block {w R f g e i j F G S β U : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (lim : M.IsLimitOrdinal β) (tr : M.TransitiveSet S) (lev : Ja_d S β U)
    (rU : M.mem R U) (wb : M.mem w β) (wU : M.mem w U)
    (cross : ∀ B,M.mem B U → ∀ a,M.mem a β → ∃ Y,M.mem Y U ∧ Relative.Ja_value_d B a Y)
    (ew : M.mem e w) (iw : M.mem i w) (jw : M.mem j w) (fU : M.mem F U) (gU : M.mem G U) :
    ∃ B,M.mem B U ∧ ∀ c,M.mem c B ↔ M.mem c R ∧ RoutedBlock w R f g e i j F G c := by
  have ut := ja_transitive_l S (ZF.models_kpi_l Z) tr lev.2
  obtain ⟨C,cU,ct,_,ins⟩ := local_envelope Z lim tr lev (real.1.isLimitOrdinal K) wb cross [F,G] (by
    simp only [List.forall_mem_cons];exact ⟨fU,gU,by simp⟩)
  have fC := ins F (by simp)
  have gC := ins G (by simp)
  let φ : Delta0UnarySchema 10 := {
    code := closedₛ localRoutedBlock_m (.bound 1) (.bound 2) (.bound 3) (.bound 4)
        (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) .newest
    delta0 := deltaₛ ld .. }
  let ρ : Env M 10 := ⟨fun n=>[w,R,f,g,e,i,j,F,G,C].get n,fun _=>e⟩
  obtain ⟨B,bU,read⟩ := plain_jensen_limit_separation Z lim tr lev rU φ ρ (Fin.cases wU (Fin.cases rU (Fin.cases (ut R rU f ((real.2 f).mpr (fn0_function_l K idx.fst))) (Fin.cases (ut R rU g ((real.2 g).mpr (fn0_function_l K idx.snd))) (Fin.cases (ut w wU e ew) (Fin.cases (ut w wU i iw) (Fin.cases (ut w wU j jw) (Fin.cases fU (Fin.cases gU (Fin.cases cU (fun j=>j.elim0)))))))))))
  refine ⟨B,bU,fun c=>(read c).trans (and_congr_right (fun _=>?_))⟩
  have l : φ.toUnarySchema.denote ρ c ↔ LocalRoutedBlock w R f g e i j F G C c := by
    simp only [schema_read,φ,localRoutedBlock_sat_l Z.1];rfl
  apply l.trans
  constructor
  · rintro ⟨a,ar,b,br,h,p,pr,q,qr,ap,bq,u,_,v,_,up,vq,uv⟩
    exact ⟨a,ar,b,br,h,p,pr,q,qr,ap,bq,u,v,up,vq,uv⟩
  · rintro ⟨a,ar,b,br,h,p,pr,q,qr,ap,bq,u,v,up,vq,uv⟩
    exact ⟨a,ar,b,br,h,p,pr,q,qr,ap,bq,u,output_in ct fC up,v,output_in ct gC vq,up,vq,uv⟩

#print axioms actual_local_block
end UltimateL.RouteA

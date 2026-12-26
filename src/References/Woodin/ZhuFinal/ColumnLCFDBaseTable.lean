import ColumnLCFDConjunctionTable
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate LCRelShape / lcRelShape_m (V) in M :=
  ⟪∀p∈V,∃c r,kpair0_sat_l(p,c,r)⟫
set_predicate LCInBoth / lcInBoth_m (θ R c r) in M :=
  ⟪c∈θ∧r∈R⟫

noncomputable def base_rows_m (φ:UnarySchema 3) {n} (D θ R H V:Term n):Formula 1 n :=
  .conj (lcRelShape_m V) (.forallE (.forallE (.iff
    (rd_entry0_m (.bound 1) .newest V.weaken.weaken)
    (.conj (lcInBoth_m θ.weaken.weaken R.weaken.weaken (.bound 1) .newest)
      (pred_m φ (fun i=>[H.weaken.weaken,.bound 1,D.weaken.weaken].get i) .newest)))))

theorem base_rows_closed (φ:UnarySchema 3) {n} (D θ R H V:Term n)
    (d:D.freeSupport=[]) (t:θ.freeSupport=[]) (r:R.freeSupport=[]) (h:H.freeSupport=[]) (v:V.freeSupport=[]):
    (base_rows_m φ D θ R H V).FreeClosed:=by
  simp only [base_rows_m,Definitional.Formula.FreeClosed]
  refine ⟨lcRelShape_m_freeClosed _ v,⟨rd_entry0_m_freeClosed _ _ _ rfl rfl (by simpa using v),?_⟩⟩
  exact ⟨lcInBoth_m_freeClosed _ _ _ _ (by simpa using t) (by simpa using r) rfl rfl,
    pred_m_freeClosed _ _ _ (Fin.cases (by simpa using h) (Fin.cases rfl (Fin.cases (by simpa using d) (fun i=>i.elim0)))) rfl⟩

noncomputable def BaseRows (φ:UnarySchema 3) (D θ R H V:M.Domain):Prop:=
  LCRelShape (M:=M) V∧∀c r,Rd_entry_d c r V↔M.mem c θ∧M.mem r R∧
    φ.denote (⟨fun i=>[H,c,D].get i,fun _=>D⟩:Env M 3) r

include Z in
theorem base_rows_read (φ:UnarySchema 3) {n} (ρ:Env M n) (D θ R H V:Term n):
    Formula.satisfies ρ (base_rows_m φ D θ R H V)↔
    BaseRows (M:=M) φ (D.eval ρ) (θ.eval ρ) (R.eval ρ) (H.eval ρ) (V.eval ρ):=by
  simp only [base_rows_m,BaseRows,Formula.satisfies_conj_iff,lcRelShape_sat_l Z.1,
    Formula.satisfies_forall_iff,Formula.satisfies_iff_iff,rd_entry0_sat_l Z.1,lcInBoth_sat_l,
    pred_sat_l,Definitional.Term.eval_weaken,Definitional.Term.eval_newest]
  apply and_congr Iff.rfl
  apply forall_congr'
  intro c
  apply forall_congr'
  intro r
  -- right-hand side is the exact test with fixed finite assignment.
  have eq : (⟨fun i=> ([H.weaken.weaken,.bound 1,D.weaken.weaken].get i).eval ((ρ.push c).push r),
      ((ρ.push c).push r).free⟩:Env M 3).bound =
    (⟨fun i=>[H.eval ρ,c,D.eval ρ].get i,fun _=>D.eval ρ⟩:Env M 3).bound:=by
    funext i
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i=>i.elim0))) i
    · simp [Definitional.Term.eval_weaken]
    · rfl
    · simp [Definitional.Term.eval_weaken]
  have sat : φ.denote (⟨fun i=> ([H.weaken.weaken,.bound 1,D.weaken.weaken].get i).eval ((ρ.push c).push r),
      ((ρ.push c).push r).free⟩:Env M 3) r ↔
    φ.denote (⟨fun i=>[H.eval ρ,c,D.eval ρ].get i,fun _=>D.eval ρ⟩:Env M 3) r:=by
      rw [UnarySchema.denote_iff,UnarySchema.denote_iff]
      exact Formula.closed_env_l φ.code.erase φ.code.closed (funext (Fin.cases rfl (fun i=>congrFun eq i)))
  exact iff_congr Iff.rfl ((and_congr Iff.rfl sat).trans and_assoc)

include Z in
theorem base_rows_unique {φ:UnarySchema 3} {D θ R H V U:M.Domain}
    (v:BaseRows φ D θ R H V) (u:BaseRows φ D θ R H U):V=U:=by
  apply Z.1.eq_of_same_members
  intro p
  constructor
  · intro pv
    obtain ⟨c,r,pair⟩:=v.1 p pv
    obtain ⟨p',pair',pu⟩:=(u.2 c r).mpr ((v.2 c r).mp ⟨p,pair,pv⟩)
    exact kpair_unique_l M Z.1 pair' pair ▸ pu
  · intro pu
    obtain ⟨c,r,pair⟩:=u.1 p pu
    obtain ⟨p',pair',pv⟩:=(v.2 c r).mpr ((u.2 c r).mp ⟨p,pair,pu⟩)
    exact kpair_unique_l M Z.1 pair' pair ▸ pv

theorem base_rows_exists (φ:UnarySchema 3) (D H:M.Domain) {θ R G:M.Domain}
    (prod:M.IsCartesianProduct I G θ R):
    ∃V,M.MemberSubset V G∧BaseRows φ D θ R H V:=by
  let ρ:Env M 4:=⟨fun i=>[θ,R,H,D].get i,fun _=>D⟩
  let ψ:UnarySchema 4:=⟨closedₛ[by
    apply (Formula.existsMem_freeClosed _ _).mpr
    refine ⟨rfl,?_⟩
    apply (Formula.existsMem_freeClosed _ _).mpr
    exact ⟨rfl,⟨kpair0_m_freeClosed _ _ _ rfl rfl rfl,
      pred_m_freeClosed _ _ _ (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0)))) rfl⟩⟩]
    Formula.existsMem (.bound 1) (Formula.existsMem (.bound 3) (.conj
      (kpair0_m (.bound 2) (.bound 1) .newest)
      (pred_m φ (fun i=>[.bound 5,.bound 1,.bound 6].get i) .newest)))⟩
  have sat p:ψ.denote ρ p↔∃c,M.mem c θ∧∃r,M.mem r R∧KPair_d M p c r∧
      φ.denote (⟨fun i=>[H,c,D].get i,fun _=>D⟩:Env M 3) r:=by
    simp only [ψ,ρ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      kpair0_sat_l Z.1,pred_sat_l]
    apply exists_congr
    intro c
    apply and_congr Iff.rfl
    apply exists_congr
    intro r
    apply and_congr Iff.rfl
    apply and_congr Iff.rfl
    exact Formula.closed_env_l φ.code.erase φ.code.closed
      (funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0))))))
  obtain ⟨V,vr⟩:=ZF.separation_exists_d Z ψ ρ G
  refine ⟨V,fun p pv=>((vr p).mp pv).1,⟨?_,?_⟩⟩
  · intro p pv
    obtain ⟨c,_,r,_,pair,_⟩:=(sat p).mp ((vr p).mp pv).2
    exact ⟨c,r,pair⟩
  · intro c r
    constructor
    · rintro ⟨p,pair,pv⟩
      obtain ⟨c',ct,r',rr,pair',test⟩:=(sat p).mp ((vr p).mp pv).2
      obtain ⟨rfl,rfl⟩:=I.injective pair pair'
      exact ⟨ct,rr,test⟩
    · rintro ⟨ct,rr,test⟩
      obtain ⟨p,pair⟩:=I.total c r
      exact ⟨p,pair,(vr p).mpr ⟨(prod p).mpr ⟨c,ct,r,rr,pair⟩,
        (sat p).mpr ⟨c,ct,r,rr,pair,test⟩⟩⟩

theorem base_table (φ:UnarySchema 3) (D θ R X:M.Domain):
    ∃B V,M.IsSetFunctionFromTo I B X V∧∀H c r,LCQuery (M:=M) B H c r↔
    M.mem H X∧M.mem c θ∧M.mem r R∧φ.denote (⟨fun i=>[H,c,D].get i,fun _=>D⟩:Env M 3) r:=by
  obtainₛ G,gp:=⟪θ × R⟫ using I
  obtainₛ V,vp:=⟪𝒫(G)⟫
  let ψ:BinarySchema 3:=⟨closedₛ[base_rows_closed φ _ _ _ _ _ rfl rfl rfl rfl rfl]
    base_rows_m φ (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest⟩
  let ρ:Env M 3:=⟨fun i=>[D,θ,R].get i,fun _=>D⟩
  have sat H U:ψ.denote ρ H U↔BaseRows φ D θ R H U:=by
    simp only [ψ,ρ,schema_eval,base_rows_read Z]; rfl
  obtain ⟨B,bf,br⟩:=ZF.exists_setFunctionFromTo_of_denote Z I ψ ρ
    (source:=X) (target:=V)
    (fun H _=>by obtain ⟨U,_,rows⟩:=base_rows_exists Z φ D H gp; exact ⟨U,(sat ..).mpr rows⟩)
    (fun H _ U U' h h'=>base_rows_unique Z ((sat ..).mp h) ((sat ..).mp h'))
    (fun H U _ h=>(vp U).mpr (fun p pu=>by
      obtain ⟨c,r,pair⟩:=((sat ..).mp h).1 p pu
      obtain ⟨ct,rr,_⟩:=((sat ..).mp h).2 c r |>.mp ⟨p,pair,pu⟩
      exact (gp p).mpr ⟨c,ct,r,rr,pair⟩))
  refine ⟨B,V,bf,fun H c r=>?_⟩
  constructor
  · rintro ⟨U,hu,cr⟩
    have h:=(br H U).mp hu
    exact ⟨h.1,(((sat ..).mp h.2).2 c r).mp cr⟩
  · rintro ⟨hx,ct,rr,test⟩
    obtain ⟨U,_,hu⟩:=bf.2.2 H hx
    exact ⟨U,hu,(((sat ..).mp ((br H U).mp hu).2).2 c r).mpr ⟨ct,rr,test⟩⟩

#print axioms base_table
end UltimateL.RouteCol.LCFD

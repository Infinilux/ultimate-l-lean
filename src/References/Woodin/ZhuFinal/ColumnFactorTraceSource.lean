import ColumnFactorSectionUnpair
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

structure FactorTraceSource (w R S A c o α η V F X : M.Domain) : Prop where
  rank : V_d J η V
  nonzero : ∃ a,M.mem a η
  sections : RelSectionSet R F V X
  carrier : ∀ x Y,Rd_entry_d x Y F → BoundFactorCarrier (M:=M) S x V Y
  trans : ∀ x Y,Rd_entry_d x Y F → M.TransitiveSet Y
  zero : ∀ x,M.mem x R → ∃ Y,Rd_entry_d x Y F ∧ M.mem o Y
  consts : M.mem S V ∧ M.mem α V ∧ M.mem w V ∧ M.mem o V ∧ M.MemberSubset R V
  section_data : ∃ t a b,M.mem t X ∧ M.mem a X ∧ M.mem b X ∧
    ∀ x t' a' b',Rd_entry_d x t' t → Rd_entry_d x a' a → Rd_entry_d x b' b →
      FactorFiniteSeed (M:=M) S x α t' ∧ FactorTraceValue (M:=M) S R A c o x a' ∧ La0_d t' b' a'

theorem factor_trace_source {w R S A c o α : M.Domain}
    (real : Baire_d J w R) (ord : ∀ a,M.mem a S → M.IsOrdinal a)
    (oa : M.IsOrdinal α) (ws : M.MemberSubset w α) (ss : M.MemberSubset S α)
    (oe : ∀ y,¬ M.mem y o)
    (capture : ∀ x U d a,M.mem x R → RelLe S c x → Seed (M:=M) S x U → RelDegree R S x d →
      (∀ y,M.mem y a ↔ M.mem y A ∧ M.mem y d) → La_d U a) :
    ∃ η V F X,FactorTraceSource Z w R S A c o α η V F X := by
  let φ : BinarySchema 6 := ⟨closedₛ factorTraceData_m (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest⟩
  let ρ : Env M 6 := ⟨fun i=>[α,o,c,A,R,S].get i,fun _=>o⟩
  have sat x p : φ.denote ρ x p ↔ FactorTraceData (M:=M) S R A c o α x p := by
    simp only [φ,schema_eval,factorTraceData_sat_l Z Z]; rfl
  obtain ⟨C,cv⟩ := ZF.collection_exists_d Z φ ρ R (fun x xr=>by
    obtain ⟨p,pd⟩ := factor_trace_data_exists Z real oa ws ss oe xr (capture x · · · xr)
    exact ⟨p,(sat x p).mpr pd⟩)
  obtain ⟨D,du⟩ := KP.exists_unionOfTwo K C R
  obtain ⟨D₁,d₁⟩ := KP.exists_insert K D S
  obtain ⟨D₂,d₂⟩ := KP.exists_insert K D₁ α
  obtain ⟨D₃,d₃⟩ := KP.exists_insert K D₂ w
  obtain ⟨D₄,d₄⟩ := KP.exists_insert K D₃ o
  obtain ⟨η,V,lev,dV⟩ := ZF.v_cover_l J Z D₄
  have tr := v_transitive_l J lev
  have ds : M.MemberSubset D V := fun x xd=>tr D₄ dV x ((d₄ x).mpr (.inl ((d₃ x).mpr (.inl ((d₂ x).mpr (.inl ((d₁ x).mpr (.inl xd))))))))
  have rV : M.MemberSubset R V := fun x xr=>ds x ((du x).mpr (.inr xr))
  have cV : M.MemberSubset C V := fun x xc=>ds x ((du x).mpr (.inl xc))
  have SV := tr D₄ dV S ((d₄ S).mpr (.inl ((d₃ S).mpr (.inl ((d₂ S).mpr (.inl ((d₁ S).mpr (.inr rfl))))))))
  have αV := tr D₄ dV α ((d₄ α).mpr (.inl ((d₃ α).mpr (.inl ((d₂ α).mpr (.inr rfl))))))
  have wV := tr D₄ dV w ((d₄ w).mpr (.inl ((d₃ w).mpr (.inr rfl))))
  have oV := tr D₄ dV o ((d₄ o).mpr (.inr rfl))
  have neη : ∃ y,M.mem y η := Classical.byContradiction fun no=>v_empty_l J (fun y hy=>no ⟨y,hy⟩) lev o oV
  obtain ⟨B,F,X,pw,ff,secs,car,trans⟩ := bound_factor_carriers Z (R:=R) (S:=S) tr
  have ffam x (xr : M.mem x R) : ∃ Y,Rd_entry_d x Y F ∧ M.mem o Y := by
    obtain ⟨Y,_,xY⟩ := ff.2.2 x xr
    obtain ⟨U,u,pair,tc⟩ := seed_exists Z S x
    exact ⟨Y,xY,(car x Y xY o).mpr ⟨oV,u,U,pair,tc,la_ordinal_l U (ZF.models_kpi_l Z) tc.1 (Structure.IsOrdinal.of_no_members oe)⟩⟩
  obtainₛ D',dr := ⟪R ∪ V⟫
  obtainₛ Q,_qr,qr := ⟪x,y ∈ D' | FactorTraceData(S,R,A,c,o,α,x,y)⟫ using J
  obtain ⟨g,gX,gr⟩ := bound_factor_choice Z real ord secs car (P:=Q) (by
    intro x xr
    obtain ⟨p,pp,pd⟩ := cv x xr
    obtain ⟨Y,xY,_⟩ := ffam x xr
    obtain ⟨t,a,b,z,U,u,pz,za,up,tc,pu,ts,av,ba⟩ := (sat x p).mp pd
    have xy : M.mem p Y := (car x Y xY p).mpr ⟨cV p pp,u,U,up,tc,pu⟩
    exact ⟨Y,p,xY,xy,(qr x p).mpr ⟨(dr x).mpr (.inl xr),(dr p).mpr (.inr (cV p pp)),
      t,a,b,z,U,u,pz,za,up,tc,pu,ts,av,ba⟩⟩)
  have data x p (xp : Rd_entry_d x p g) := ((qr x p).mp (gr x p xp)).2.2
  obtain ⟨t,z,tX,zX,tl,zr⟩ := section_unpair Z real ord secs car trans (fun x xr=> (ffam x xr).imp fun Y h=>h.1)
    gX (fun x p xp=>by obtain ⟨t,a,b,z,U,u,pz,za,up,tc,pu,ts,av,ba⟩ := data x p xp; exact ⟨t,z,pz⟩)
  have zpair x z' (xz' : Rd_entry_d x z' z) : ∃ a b,KPair_d M z' a b := by
    obtain ⟨p,t',xp,pt⟩ := zr x z' xz'
    obtain ⟨t,a,b,z'',U,u,pz,za,up,tc,pu,ts,av,ba⟩ := data x p xp
    exact ⟨a,b,(kpair_injective_l M pt pz).2.symm ▸ za⟩
  obtain ⟨a,b,aX,bX,al,br⟩ := section_unpair Z real ord secs car trans (fun x xr=> (ffam x xr).imp fun Y h=>h.1) zX zpair
  refine ⟨η,V,F,X,lev,neη,secs,car,trans,ffam,⟨SV,αV,wV,oV,rV⟩,t,a,b,tX,aX,bX,?_⟩
  intro x t' a' b' xt xa xb
  obtain ⟨p,z',xp,pt⟩ := tl x t' xt
  obtain ⟨t0,a0,b0,z0,U,u,pz,za,up,tc,pu,ts,av,ba⟩ := data x p xp
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M pt pz
  obtain ⟨z1,b1,xz1,z1a⟩ := al x a' xa
  obtain ⟨p1,t1,xp1,p1z⟩ := zr x z1 xz1
  have eqp : p1=p := (fn0_function_l K ((secs g).mp gX).1).1.2 x p1 p xp1 xp
  subst p1
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M p1z pt
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M z1a za
  obtain ⟨z2,a2,xz2,z2b⟩ := br x b' xb
  have eqz := (fn0_function_l K ((secs z).mp zX).1).1.2 x z2 z1 xz2 xz1
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M (eqz ▸ z2b) z1a
  exact ⟨ts,av,ba⟩

#print axioms factor_trace_source
end UltimateL.RouteCol

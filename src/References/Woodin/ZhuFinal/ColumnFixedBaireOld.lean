import ColumnFixedBaireValue
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

theorem fixed_baire_literal {w R D V X H Q h B g b y p : M.Domain}
    (real : Baire_d J w R) (ultra : Maximal_d (ℳ:=M) D H)
    (space : M.IsFunctionSpace J X D V) (gx : M.mem g X)
    (read : FactorCollapseRead (factorId M) X H Q h B)
    (yr : M.mem y R) (pu : M.mem p H) (hit : ∀d,M.mem d p→Rd_entry_d d y g)
    (br : Fn0_d w w b)
    (digits : ∀ n v,M.mem n w → M.mem v w →
      (Rd_entry_d n v b ↔ GroundLarge (fun q=>M.mem q H)
          (fun x=>∃ t,Rd_entry_d x t g ∧ Rd_entry_d n v t))) :
    b=y := by
  apply factor_real_equal Z (factorId M) read br (fn0_of_function_l K ((real.2 y).mp yr))
  intro n v nw vw
  refine (digits n v nw vw).trans ?_
  constructor
  · rintro ⟨q,qu,law⟩
    obtain ⟨u,uu,up,uq⟩ := ultra.1.2.2.2 p q pu qu
    obtain ⟨x,xu⟩ := ultra.2.1 u uu
    obtain ⟨t,xt,nt⟩ := law x (uq x xu)
    have ty := ((space g).mp gx).1.2 x t y xt (hit x (up x xu))
    exact ty ▸ nt
  · intro ny
    exact ⟨p,pu,fun x xp=>⟨y,hit x xp,ny⟩⟩

theorem fixed_baire_old {w R D V X H Q h B g b x : M.Domain}
    (real : Baire_d J w R) (ultra : Maximal_d (ℳ:=M) D H) (cc : Cc_d w D H)
    (space : M.IsFunctionSpace J X D V) (gx : M.mem g X)
    (read : FactorCollapseRead (factorId M) X H Q h B)
    (xr : M.mem x R)
    (br : Fn0_d w w b)
    (large : GroundLarge (fun p=>M.mem p H) (fun x=>∃ y,Rd_entry_d x y g ∧ M.mem y R))
    (digits : ∀ n v,M.mem n w → M.mem v w →
      (Rd_entry_d n v b ↔ GroundLarge (fun q=>M.mem q H)
          (fun x=>∃ t,Rd_entry_d x t g ∧ Rd_entry_d n v t))) :
    M.mem b V := by
  obtain ⟨p,pu,hit⟩ := large
  have gf := (space g).mp gx
  obtainₛ (point) f,ff,fr := ⟪d∈D ↦ y∈R | (d∈p ∧ rd_entry0_sat_l(d,y,g)) ∨ (d∉p ∧ y=x)⟫ using J
  case value =>
    intro d dd
    by_cases dp : M.mem d p
    · obtain ⟨y,dy,yr⟩ := hit d dp
      exact ⟨y,yr,.inl ⟨dp,dy⟩,fun z h=>h.elim (fun h=>gf.1.2 d y z dy h.2) (fun h=>(h.1 dp).elim)⟩
    · exact ⟨x,xr,.inr ⟨dp,rfl⟩,fun z h=>h.elim (fun h=>(dp h.1).elim) (fun h=>h.2.symm)⟩
  obtain ⟨y,q,yr,qu,qr⟩ := cc_real_constant Z real ultra cc ff
  obtain ⟨s,su,sp,sq⟩ := ultra.1.2.2.2 p q pu qu
  have sh d (ds : M.mem d s) : Rd_entry_d d y g := by
    have df := ((qr d).mp (sq d ds)).2
    rcases ((fr d y).mp df).2 with ⟨_,dy⟩|⟨np,_⟩
    · exact dy
    · exact (np (sp d ds)).elim
  obtain ⟨d,ds⟩ := ultra.2.1 s su
  have yV := gf.output_mem_of_pairMember (sh d ds)
  exact (fixed_baire_literal Z real ultra space gx read yr su sh br digits).symm ▸ yV

#print axioms fixed_baire_literal
#print axioms fixed_baire_old
end UltimateL.RouteCol

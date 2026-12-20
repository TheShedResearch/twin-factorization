import Rev4Core.ReviewRank
import Rev4Core.ReviewDivisorRank
import Rev4Core.ReviewGrid
import Rev4Core.ReviewDivisorGrid
import Rev4Core.ReviewGrowth

#print axioms ReviewRank.support_bound
#print axioms DivGraph.review_rank_bound
#print axioms DivGraph.review_rank_bound_counts
#print axioms ReviewGrid.grid_bound
#print axioms ReviewGrid.grid_bound_embed
#print axioms DivGraph.review_grid_rank
#print axioms DivGraph.review_growth_conditional

#check DivGraph.review_rank_bound_counts
#check DivGraph.review_grid_rank
#check DivGraph.review_growth_conditional
